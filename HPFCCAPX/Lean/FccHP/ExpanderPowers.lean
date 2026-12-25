module

public import FccHP.ExpanderPad
public import Mathlib.Data.Nat.Log

/-! Reduce all vertex counts to powers of one fixed base. The explicit
ceiling logarithm controls the multiplicity of the padding. -/
@[expose] public section
namespace FccHP.Expander
variable {n m c D : ℕ}

abbrev Powers (c D : ℕ) := ∀ t : ℕ, Equiv.Perm (Fin (c^t) × Fin D)

theorem cap (base : 1 < c) (hn : 0 < n) : c ^ Nat.clog c n ≤ c*n := by
  cases h : Nat.clog c n with
  | zero =>
    rw [pow_zero]
    exact Nat.mul_pos (by omega) hn
  | succ t =>
    have e := (Nat.lt_clog_iff_pow_lt base (x := n) (y := t)).mp (by omega)
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ e.le

def allSizes (base : 1 < c) (P : Powers c D) (n : ℕ) : Equiv.Perm (Fin n × Fin (c*D)) :=
  if h : 0 < n then pad (cap base h) (P (Nat.clog c n)) else Equiv.refl _

theorem all_cuts (base : 1 < c) {P : Powers c D} (h : ∀ t, Cuts (P t)) (n : ℕ) :
    Cuts (allSizes base P n) := by
  unfold allSizes
  split
  · exact pad_cuts (Nat.le_pow_clog base n) _ (h _)
  obtain rfl : n = 0 := by omega
  intro u
  simp [color]

end FccHP.Expander
