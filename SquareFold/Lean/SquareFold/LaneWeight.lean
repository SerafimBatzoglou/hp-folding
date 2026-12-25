module

public import SquareFold.LaneChain

/-! Small nonnegative counts, sums and comparisons in each field. -/
@[expose] public section
namespace SquareFold.Lane

variable {m n x y d u v i : ℕ} {f g : ℕ → ℕ}

theorem weight_step (d x : ℕ) :
    weight (d+1) x = weight d x + (x.testBit d).toNat := by
  rw [weight,word,List.ofFn_succ',List.concat_eq_append,List.count_append,List.count_singleton]
  change weight d x + (if (x.testBit d == true) = true then 1 else 0) = _
  cases x.testBit d <;> rfl

theorem weight_bound (d x : ℕ) : weight d x ≤ d := by
  simpa [weight,word] using (List.count_le_length (a := true) (l := word d x))

theorem weight_pad (l : u ≤ d) (h : x < 2^u) : weight d x = weight u x := by
  induction d with
  | zero => rw [show u=0 by omega]
  | succ d ih =>
    by_cases e : u = d+1
    · rw [e]
    have p := h.trans_le (Nat.pow_le_pow_right (by decide) (by omega : u ≤ d))
    rw [weight_step,ih (by omega),Nat.testBit_lt_two_pow p]
    rfl

structure Bounded (n x : ℕ) (f : ℕ → ℕ) (u : ℕ) : Prop where
  view : View n x f
  bound : ∀ i, i < n → f i ≤ u

def same (n x y : ℕ) := nonzero n (x ^^^ y) ^^^ ones n

namespace Bounded

theorem six (h : fits n 6 x) : Bounded n x (read x) 63 :=
  let a := fit_fields (by decide) h
  ⟨a.1,fun i b => Nat.le_of_lt_succ (a.2 i b)⟩

theorem one (n : ℕ) : Bounded n (ones n) (fun _ => 1) 1 := ⟨one_view n,fun _ _ => le_rfl⟩

theorem const (n : ℕ) (h : d ≤ u) (sm : u < B := by decide) :
    Bounded n (broadcast n d) (fun _ => d) u := ⟨broadcast_view n (h.trans_lt sm),fun _ _ => h⟩

theorem plus (p : Bounded n x f u) (q : Bounded n y g v) (sm : u+v < B := by decide) :
    Bounded n (x+y) (fun i => f i+g i) (u+v) := by
  have t (j : ℕ) (h : j < n) := Nat.add_le_add (p.bound j h) (q.bound j h)
  exact ⟨p.view.plus q.view (fun j h => (t j h).trans_lt sm),t⟩

theorem minus (p : Bounded n x f u) (q : Bounded n y g v) (h : ∀ j, j < n → g j ≤ f j) :
    Bounded n (x-y) (fun i => f i-g i) u :=
  ⟨p.view.minus q.view h,fun j hj => (Nat.sub_le _ _).trans (p.bound j hj)⟩

theorem narrow (p : Bounded n x f u) (sm : u < R := by decide) : Narrow n x f :=
  ⟨p.view,fun j h => (p.bound j h).trans_lt sm⟩

theorem nz (p : Bounded n x f u) (hi : i < n) (sm : u < R := by decide) :
    on (nonzero n x) i ↔ f i ≠ 0 :=
  ((p.narrow sm).active.iff_on hi).trans (iff_of_eq decide_eq_true_eq)

theorem gt_iff (p : Bounded n x f u) (q : Bounded n y g v) (hi : i < n)
    (su : u < R := by decide) (sv : v < R := by decide) :
    on (gt n x y) i ↔ g i < f i :=
  (((p.narrow su).later (q.narrow sv)).iff_on hi).trans (iff_of_eq decide_eq_true_eq)

theorem same_iff (p : Bounded n x f u) (q : Bounded n y g v) (hi : i < n)
    (su : u < R := by decide) (sv : v < R := by decide) :
    on (same n x y) i ↔ f i = g i := by
  have r : Narrow n (x ^^^ y) (fun j => f j ^^^ g j) :=
    ⟨p.view.bxor q.view, fun j h =>
      Nat.xor_lt_two_pow ((p.bound j h).trans_lt su) ((q.bound j h).trans_lt sv)⟩
  rw [same,invert hi,r.active.iff_on hi,decide_eq_true_eq,not_not]
  constructor
  · intro h
    have e := congrArg (fun a => a ^^^ g i) h
    simpa [Nat.xor_assoc] using e
  intro h
  rw [h,Nat.xor_self]

end Bounded

def weights (n x : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => weights n x d + pick n x d

theorem weights_ok (p : View n x f) (l : d ≤ 128) :
    Bounded n (weights n x d) (fun i => weight d (f i)) d := by
  induction d with
  | zero =>
    exact ⟨(View.zero n).map (by simp [weight,word]),fun i _ => weight_bound _ _⟩
  | succ d ih =>
    have q : Bounded n (pick n x d) (fun i => ((f i).testBit d).toNat) 1 :=
      ⟨pick_view p (by omega),fun i _ => by cases (f i).testBit d <;> decide⟩
    simp only [weights,weight_step]
    exact (ih (by omega)).plus q (l.trans_lt (by decide))

end SquareFold.Lane
