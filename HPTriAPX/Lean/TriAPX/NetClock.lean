module
public import TriAPX.UnitClear

/-! Remove the lengths of the two long paths from the global clock.
The remainder accumulates less than J at each new visit. -/
@[expose] public section
namespace TriAPX.Slots.Outer
variable {k i : ℕ} {T : ℤ} (A : Outer k T)
local notation "J" => spanBudget k T

def discount (i : ℕ) :=
  (if 6*k ≤ i then A.inset.path.len else 0) + (if 7*k ≤ i then A.S.boundary.len else 0)

theorem net_step (a : 0 < i) (b : i < 8*k) :
    0 ≤ (A.cut i a b).len + A.discount (i-1) - A.discount i ∧
    2*((A.cut i a b).len + A.discount (i-1) - A.discount i) < J := by
  have := A.budget_pos
  rcases A.classify a b with ⟨e,t⟩|⟨e,t⟩|⟨h,t⟩ <;> rw [t] <;> unfold discount
  · split_ifs <;> omega
  · split_ifs <;> omega
  have p := h.G
  have q := h.L
  have u := (A.rack.join i h).nonneg
  have v : 2*(A.rack.join i h).len < J := h.budget A.pitch_pos
  split_ifs <;> omega

theorem net (b : i < 8*k) :
    0 ≤ A.spine.clock i b + (A.spine.piece i b).len - A.discount i ∧
    A.spine.clock i b + (A.spine.piece i b).len - A.discount i < ((i : ℤ)+1)*J := by
  induction i with
  | zero =>
    have t : A.discount 0 = 0 := by
      have := A.live
      unfold discount
      split_ifs <;> omega
    rw [A.spine.clock_zero,t]
    have u := (A.spine.piece 0 b).nonneg
    have v : 4*(A.spine.piece 0 b).len < J := (A.rack.unit 0 b).budget _
    push_cast
    omega
  | succ i ih =>
    have h : i < 8*k := by omega
    have := ih h
    have u := (A.spine.piece (i+1) b).nonneg
    have v : 4*(A.spine.piece (i+1) b).len < J := (A.rack.unit _ b).budget _
    have t := A.net_step (i := i+1) (by omega) b
    rw [A.spine.increment (by omega) b]
    change 0 ≤ A.spine.clock i h + (A.spine.piece i h).len + (A.cut (i+1) (by omega) b).len +
      (A.spine.piece (i+1) b).len - A.discount (i+1) ∧
      A.spine.clock i h + (A.spine.piece i h).len + (A.cut (i+1) (by omega) b).len +
      (A.spine.piece (i+1) b).len - A.discount (i+1) < _
    rw [Nat.add_sub_cancel] at t
    push_cast
    rw [add_mul,one_mul]
    omega

theorem core_net :
    0 ≤ A.core.len - A.inset.path.len - A.S.boundary.len ∧
    A.core.len - A.inset.path.len - A.S.boundary.len < (8*(k : ℤ))*J := by
  have := A.live
  have m := A.net (i := 8*k-1) (by omega)
  have d : A.discount (8*k-1) = A.inset.path.len + A.S.boundary.len := by
    rw [discount,ite_eq_left (by omega),ite_eq_left (by omega)]
  rw [d,show ((↑(8*k-1) : ℤ)+1) = 8*k by omega] at m
  rw [core,A.spine.all.len]
  omega

end TriAPX.Slots.Outer
