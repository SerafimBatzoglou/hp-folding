module

public import CubicHP.RowGaps

/-! Edited positions are strictly ordered by rank, then by the
real/dummy bit. A dummy can only occupy a long physical interval. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Opt

def Slot.key (p : Slot) := 2*p.rank + p.cost

theorem Slot.cost_le (p : Slot) : p.cost ≤ 1 := by
  unfold cost; cases p.dummy <;> decide

theorem Action.window {a : Action} (e : a.OK) (k i : ℕ) {p : Slot}
    (m : p ∈ a.slots k i) :
    k ≤ p.rank ∧ p.rank < k+a.width ∧
    (p.dummy → p.rank = k+(a.width-1) ∧ a.long) := by
  rcases List.mem_append.mp m with r|r
  · obtain ⟨j,b,rfl⟩ := List.mem_map.mp r
    have := (Action.mem_survivors _ |>.mp b).1
    simp only [Bool.false_eq_true, false_implies, and_true]
    omega
  · split at r
    next b =>
      obtain rfl := List.mem_singleton.mp r
      simp only [true_implies]
      have := e.fits.1
      exact ⟨by omega,by omega, trivial,(Bool.and_eq_true _ _ |>.mp b).2⟩
    next => cases r

theorem Action.order (a : Action) (k i : ℕ) :
    (a.slots k i).Pairwise (fun p q => p.key < q.key) := by
  unfold slots
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_map.mpr ?_,?_,?_⟩
  · have h : a.survivors.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    exact h.imp fun {j r} b => by simp only [Slot.key,Slot.cost,Bool.toNat_false]; omega
  · split <;> simp
  · intro p u q v
    obtain ⟨j,b,rfl⟩ := List.mem_map.mp u
    have := (Action.mem_survivors _ |>.mp b).1
    split at v
    · obtain rfl := List.mem_singleton.mp v
      simp only [Slot.key,Slot.cost,Bool.toNat_false,Bool.toNat_true]
      omega
    · cases v

theorem by_rank {xs : List Action} (e : ∀ a ∈ xs, a.OK) (k i : ℕ) :
    (generate xs k i).Pairwise (fun p q => p.key < q.key) ∧
    ∀ p ∈ generate xs k i, k ≤ p.rank := by
  induction xs generalizing k i with
  | nil => simp [generate]
  | cons a xs ih =>
    have h := e a List.mem_cons_self
    obtain ⟨r,l⟩ := ih (fun u m => e u (List.mem_cons_of_mem _ m)) (k+a.width) (i+1)
    rw [generate]
    constructor
    · refine List.pairwise_append.mpr ⟨a.order _ _,r,?_⟩
      intro p u q v
      have := (Action.window h k i u).2.1
      have := l q v
      have := p.cost_le
      unfold Slot.key
      omega
    · intro p m
      rcases List.mem_append.mp m with b|b
      · exact (Action.window h k i b).1
      · exact (Nat.le_add_right _ _).trans (l p b)

def Inside (s : Stream) (p : Slot) :=
  p.rank ≤ s.length ∧ (p.dummy → p.rank < s.length ∧ ¬short (entry s p.rank))

theorem placed {l h : Bool} {s : Stream} {ds : List Opt.Move} (f : Follows l h s ds)
    {r : Stream} {k : ℕ} (b : k ≤ r.length) (d : r.drop k = s) (i : ℕ) :
    ∀ p ∈ generate (issue s ds) k i, Inside r p := by
  induction f generalizing k i with
  | nil =>
    intro p m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨b,by simp⟩
  | @cons u v q ds z g _ ih =>
    have len := congrArg List.length d
    rw [List.length_drop,List.length_append] at len
    let a := action (u++v) ⟨u.length,q⟩
    have e : a.OK := ⟨(safe g z).1,(safe g z).2.2 a.long⟩
    have width : a.width = u.length := rfl
    intro p m
    rw [issue,generate] at m
    rcases List.mem_append.mp m with x|x
    · obtain ⟨_,t,c⟩ := Action.window e k i x
      refine ⟨by omega,fun y => ⟨by omega,?_⟩⟩
      obtain ⟨j,h⟩ := c y
      change (!short (entry (u++v) (u.length-1))) = true at h
      rw [← d] at h
      rw [j,width]
      simpa only [entry,List.getElem?_drop,Bool.not_eq_true',Bool.not_eq_true] using h
    · have u' : r.drop (k+u.length) = v := by rw [← List.drop_drop,d,List.drop_left]
      apply ih (by omega : k+u.length ≤ r.length) u' (i+1) p
      simpa only [action,List.drop_left] using x

theorem placed_row (w : Word) (i : Bool) (t : Bands.Index) :
    (lists w i t).Pairwise (fun p q => p.key < q.key) ∧
    ∀ p ∈ lists w i t, Inside (row w i t.2.2) p := by
  have a := selected t.1 t.2.1 (row w i t.2.2)
  exact ⟨(by_rank a.valid 0 0).1,placed (follows _ _ _) (Nat.zero_le _) rfl 0⟩

end CubicHP.Ratio.Frontier.Interval.Edit
