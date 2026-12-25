module

public import CubicHP.WeaveTime

/-! A second output of the optimizer records how many primary H's
each marker consumes. Its prefix sums are absolute primary ranks.
The invariant below also certifies the witnesses of each interval. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
open Arm Suffix
noncomputable section

/-- Primary ranks are relative to the entire arm, even in a borrowed
piece. A rank equal to the total count points just past the arm. -/
def primaryAt (p : ℕ → Prop) (N j : ℕ) := tally.locate p N j

def Direct (p : ℕ → Prop) (t : ℕ → ℕ) (N j k : ℕ) :=
  let u := primaryAt p N j
  let v := primaryAt p N k
  v < N ∧ u+1 < v ∧ t u+2 < t v ∧ t (v-1)+1 = t v

/-- h+2 omitted primaries and h+4 later secondary H's, before the
next marker. Additional primaries among these later H's are allowed. -/
structure Supply (p : ℕ → Prop) (N j k h : ℕ) : Prop where
  early : j+h+2 < k
  late : primaryAt p N (j+h+2) + (k-(j+h+2)) + (h+4) ≤ primaryAt p N k

/-- Keep the actual signed input and legal choice for singles. Thus
the small timing tests can be used again when drawing the interval. -/
def SingleSource (p : ℕ → Prop) (t : ℕ → ℕ) (N j k c : ℕ) :=
  ∃ i n b s d q h kind, Small p i n b ∧ n ≤ N ∧ b ≤ tally p i ∧
    b ≤ s ∧ s+1+q ≤ sites p i n+b ∧ j = tally p i-b+s ∧ k = j+1+q ∧
    0 < h ∧ h ≤ q ∧ 0 < (row p t i n b).y (s+q) ∧
    Kind.fits (row p t i n b) s d q h kind ∧ kind.tag h = .single c

def Backed (p : ℕ → Prop) (t : ℕ → ℕ) (N j k : ℕ) : Tag → Prop
  | .quiet d => k = j+1 ∧ (d = true → Direct p t N j k)
  | .single c => SingleSource p t N j k c
  | .double h _ => Supply p N j k h

inductive Frame (p : ℕ → Prop) (t : ℕ → ℕ) (N : ℕ) : ℕ → ℕ → Tags → List ℕ → Prop
  | nil (i : ℕ) : Frame p t N i i [] []
  | cons {i k d : ℕ} {x : Tag} {xs : Tags} {ds : List ℕ} :
      0 < d → Backed p t N i (i+d) x → Frame p t N (i+d) k xs ds →
      Frame p t N i k (x::xs) (d::ds)

def ordinal (ds : List ℕ) (i : ℕ) := (ds.take i).sum

variable {p : ℕ → Prop} {t : ℕ → ℕ} {N i j k b d : ℕ} {xs ys : Tags} {ds es : List ℕ}

namespace Frame

theorem size (f : Frame p t N i j xs ds) : ds.length = xs.length ∧ i+ds.sum = j := by
  induction f with
  | nil => simp
  | cons _ _ _ ih =>
    simp only [List.length_cons,List.sum_cons]
    omega

theorem append (f : Frame p t N i j xs ds) (g : Frame p t N j k ys es) :
    Frame p t N i k (xs++ys) (ds++es) := by
  induction f with
  | nil => exact g
  | cons a v _ ih => exact .cons a v (ih g)

theorem extract (f : Frame p t N i j xs ds) (u : k < xs.length) :
    ordinal ds k < ordinal ds (k+1) ∧
      Backed p t N (i+ordinal ds k) (i+ordinal ds (k+1)) (Arm.read xs k) := by
  induction f generalizing k with
  | nil => simp at u
  | @cons i j d x xs ds w v _ ih =>
    cases k with
    | zero => simpa [ordinal,Arm.read] using And.intro w v
    | succ k =>
      obtain ⟨l,h⟩ := ih (k := k) (by simpa using u)
      simpa [ordinal,Arm.read,Nat.add_assoc] using And.intro l h

theorem strict (f : Frame p t N i j xs ds) (a : b < k) (u : k ≤ xs.length) :
    ordinal ds b < ordinal ds k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have q := (f.extract (k := k) (by omega)).1
    rcases Nat.eq_or_lt_of_le (show b ≤ k by omega) with e|l
    · rwa [e]
    exact (ih l (by omega)).trans q

theorem finish (f : Frame p t N i j xs ds) : i+ordinal ds xs.length = j := by
  rw [ordinal,← f.size.1,List.take_length,f.size.2]

theorem lend_one (f : Frame p t N i j xs ds) (a : Free xs) :
    Frame p t N i (j-1) (trim xs 1) (ds.take (ds.length-1)) := by
  induction f with
  | nil =>
    obtain ⟨zs,h⟩ := a
    simp at h
  | @cons i j d x xs ds w v tail ih =>
    obtain ⟨zs,h⟩ := a
    cases zs with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      cases tail
      have y := v.1
      simp only [trim,List.length_cons,List.length_nil,Nat.add_sub_cancel,List.take_zero]
      rw [y,Nat.add_sub_cancel]
      exact .nil _
    | cons y ys =>
      rw [List.cons_append,List.cons.injEq] at h
      have h' := ih ⟨ys,h.2⟩
      have ne : 0 < xs.length := by rw [h.2]; simp
      have nd := tail.size.1
      unfold trim at *
      rw [List.length_cons,List.length_cons,Nat.add_sub_cancel,Nat.add_sub_cancel,
        show (x::xs).take xs.length = x::xs.take (xs.length-1) by
          conv => lhs; arg 1; rw [show xs.length = xs.length-1+1 by omega]
          rfl,
        show (d::ds).take ds.length = d::ds.take (ds.length-1) by
          conv => lhs; arg 1; rw [show ds.length = ds.length-1+1 by omega]
          rfl]
      exact .cons w v h'

theorem lend (f : Frame p t N i j xs ds) (u : b ≤ 1) (a : b = 1 → Free xs) :
    Frame p t N i (j-b) (trim xs b) (ds.take (ds.length-b)) := by
  rcases show b=0 ∨ b=1 by omega with rfl|rfl
  · simpa [trim] using f
  exact f.lend_one (a rfl)

end Frame

theorem pos_rank (u : j < tally p N) :
    primaryAt p N j < N ∧ p (primaryAt p N j) ∧ tally p (primaryAt p N j) = j :=
  tally.locate_spec u

theorem pos_tally (p : ℕ → Prop) (h : k ≤ tally p N) : tally p (primaryAt p N k) = k := by
  rcases h.eq_or_lt with e|l
  · rw [primaryAt,tally.locate_end e.ge,e]
  exact (pos_rank l).2.2

theorem pos_lower (h : i ≤ N) (v : tally p i ≤ k) : i ≤ primaryAt p N k := by
  by_cases a : k < tally p N
  · exact le_of_not_gt fun z => v.not_gt ((tally.locate_lt a).mp z)
  rw [primaryAt,tally.locate_end (by omega)]
  exact h

theorem pos_lt (a : j < k) (u : k ≤ tally p N) : primaryAt p N j < primaryAt p N k := by
  have := (pos_rank (show j < tally p N by omega)).2.2
  have := pos_tally p u
  by_contra! b
  have := tally.mono p b
  omega

end
end CubicHP.Ratio.LocalPlan
