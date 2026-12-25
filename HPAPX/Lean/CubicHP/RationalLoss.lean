module

public import CubicHP.Precision

/-! Pass between exact rational approximation factors and the integer
    inequalities used in the geometric and threshold calculations. -/
@[expose] public section
namespace CubicHP.Ratios
open Threshold
variable {A : ℕ} (pa : 0 < A)

variable {W : Type} (I : Instance W)

/-- Compare to every feasible source solution, also for zero values. -/
def meets (x : Factor) (w : W) :=
  I.feasible w = true ∧ ∀ z, I.feasible z = true →
    if I.maximize then (I.value z : ℚ) ≤ x.val * I.value w
    else (I.value w : ℚ) ≤ x.val * I.value z

def close {w : Word} (y : Factor) (f : Fold w) :=
  (optimum w : ℚ) ≤ y.val * f.score

theorem shrink {w : Word} {y : Factor} {f : Fold w} {B : ℕ}
    (pos : 0 < B) (limit : y.val ≤ 1 + 1 / (B : ℚ)) (good : close y f) :
    Approx f 1 B := by
  have le := le_trans good (mul_le_mul_of_nonneg_right limit (Nat.cast_nonneg _))
  have bp : 0 < (B : ℚ) := Nat.cast_pos.mpr pos
  have b := mul_le_mul_of_nonneg_left le bp.le
  rw [← mul_assoc,mul_add,mul_one,mul_div_cancel₀ _ bp.ne'] at b
  exact ⟨pos,by exact_mod_cast b⟩

theorem compare {v u a b : ℕ} {x : Factor} (pv : 0 < v) (bound : (u:ℚ)/v ≤ x.val)
    (ok : v*a ≤ u*b) : (a:ℚ) ≤ x.val*b := by
  have cast : (v:ℚ)*a ≤ (u:ℚ)*b := by exact_mod_cast ok
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr pv),mul_comm]
  exact cast

theorem widen {v u : ℕ} {x : Factor} {w : W} (pv : 0 < v)
    (bound : (u:ℚ)/v ≤ x.val) (ok : I.ratio u v w) : meets I x w := by
  refine ⟨ok.1,fun z hz => ?_⟩
  have cmp := ok.2 z hz
  split at cmp <;> simp_all only [↓reduceIte] <;> exact compare pv bound cmp

theorem baseline (xs : List W) (seed : I.ratio A 1 I.seed) :
    I.ratio A 1 (I.select xs) := by
  induction xs with
  | nil => exact seed
  | cons y ys ih =>
    rw [Instance.select]
    split
    · rename_i h
      refine ⟨(Bool.and_eq_true _ _ |>.mp h).1,fun z hz => ?_⟩
      have cmp := ih.2 z hz
      cases e : I.maximize <;> simp [Instance.better,e] at h cmp ⊢
      · exact h.2.trans cmp
      · exact cmp.trans (Nat.mul_le_mul_left _ h.2)
    · exact ih

include pa in
theorem result (q Δ : ℕ) (x : Factor) {w : Word} (f : Fold w) (y : W)
    (seed : I.ratio A 1 y)
    (good : close (ratioIso q Δ pa x) f)
    (rule : Approx f 1 (2 ^ parameter q Δ (tests A (precision A x))) →
      I.ratio (precision A x + 1) (precision A x) y) : meets I x y := by
  by_cases z : ⌊coord A x⌋₊ = 0
  · exact widen I (by decide) (by simpa using large x z) seed
  have p : 0 < precision A x := Nat.succ_pos _
  apply widen I p _ (rule (shrink (Nat.pow_pos (by decide)) (allowed pa q Δ x z) good))
  rw [Nat.cast_add,Nat.cast_one,add_div,div_self (Nat.cast_ne_zero.mpr p.ne')]
  exact requested pa x

end CubicHP.Ratios
