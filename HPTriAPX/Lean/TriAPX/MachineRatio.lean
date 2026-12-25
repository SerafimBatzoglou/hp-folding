module
public import TriAPX.RatioBudget

/-! A single computable order isomorphism on all rational factors > 1.
Both machines are independent of the source instance. -/
@[expose] public section
namespace TriAPX.Transfer
open Source.Ternary CubicHP.Ratios CubicHP.Machine

def close {w : Word} (r : Factor) (f : Fold w) :=
  (optimum w : ℚ) ≤ r.val * f.score

theorem narrow {w : Word} {r : Factor} {f : Fold w} {a b : ℕ}
    (p : 0 < a) (le : a ≤ b) (limit : r.val ≤ 1 + 1 / (b : ℚ))
    (h : close r f) : Approx f 1 a := by
  have bp : 0 < (a : ℚ) := Nat.cast_pos.mpr p
  have u := limit.trans (add_le_add_right
    (one_div_le_one_div_of_le bp (Nat.cast_le.mpr le)) _)
  have l := le_trans h (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _))
  have z := mul_le_mul_of_nonneg_left l bp.le
  rw [← mul_assoc,mul_add,mul_one,mul_div_cancel₀ _ bp.ne'] at z
  exact ⟨p,by exact_mod_cast z⟩

variable {T : Task} (A : T.Approximation)

def ratio : Factor ≃o Factor := ratioIso gap.budget 0 A.pos

theorem machines : Computes request request (ratio A) ∧
    Computes request request (ratio A).symm :=
  ⟨Stack.ratio_machine A.pos _ _,Stack.reverse_machine A.pos _ _⟩

theorem near {w : Word} (r : Factor) (f : Fold w)
    (nz : ⌊coord A.B r⌋₊ ≠ 0) (h : close (ratio A r) f) :
    Approx f 1 (gap.weights (CubicHP.Machine.levels A r)).denom :=
  narrow (Nat.succ_pos _) (gap.fits _) (allowed A.pos _ _ r nz) h

theorem relax (r : Factor) {w : Word} (f : Fold w) (y : CubicHP.BinarySource.Candidate)
    (x : T.Input) (seed : (source A x).ratio A.B 1 y) (good : close (ratio A r) f)
    (rule : Approx f 1 (gap.weights (CubicHP.Machine.levels A r)).denom →
      (source A x).ratio (precision A.B r + 1) (precision A.B r) y) :
    meets (source A x) r y := by
  by_cases z : ⌊coord A.B r⌋₊ = 0
  · exact widen _ (by decide) (by simpa using large r z) seed
  have p : 0 < precision A.B r := Nat.succ_pos _
  apply widen _ p _ (rule (near A r f z good))
  rw [Nat.cast_add,Nat.cast_one,add_div,div_self (Nat.cast_ne_zero.mpr p.ne')]
  exact requested A.pos r

end TriAPX.Transfer
