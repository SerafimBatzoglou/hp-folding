module

public import CubicHP.StackIndex

/-! Compare two binary numbers from the low end, padding missing bits with zero. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial Wires

def decideBit (a b c : Bool) := if a then (b && c) else (b || c)

theorem decide_bit (p q : ℕ) (a b c : Bool) :
    (p < q ∨ p = q ∧ decideBit a b c = true) ↔
    (2*p+a.toNat < 2*q+b.toNat ∨ 2*p+a.toNat = 2*q+b.toNat ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> simp [decideBit] <;> omega

def partialCmp (x y : Tape) : ℕ → Bool
  | 0 => true
  | i+1 => decideBit (((x.drop i).head?).getD false) (((y.drop i).head?).getD false)
      (partialCmp x y i)

theorem drop_value (x : Tape) (i : ℕ) :
    Wires.value (x.drop i) = 2 * Wires.value (x.drop (i+1)) +
      ((x.drop i).head?.getD false).toNat := by
  rw [← List.drop_drop]
  cases x.drop i <;> rfl

theorem invariant_cmp (x y : Tape) (i : ℕ) :
    (Wires.value (x.drop i) < Wires.value (y.drop i) ∨
      Wires.value (x.drop i) = Wires.value (y.drop i) ∧ partialCmp x y i = true) ↔
    Wires.value x ≤ Wires.value y := by
  induction i with
  | zero => simp [partialCmp,le_iff_lt_or_eq]
  | succ i ih =>
    rw [partialCmp,decide_bit,← drop_value,← drop_value]
    exact ih

theorem result_cmp (x y : Tape) :
    partialCmp x y (x.length+y.length) = decide (Wires.value x ≤ Wires.value y) := by
  apply Bool.eq_iff_iff.mpr
  simpa [List.drop_eq_nil_of_le (Nat.le_add_right x.length y.length),
    List.drop_eq_nil_of_le (Nat.le_add_left y.length x.length)] using
    invariant_cmp x y (x.length+y.length)

end CubicHP.Machine.Stack
