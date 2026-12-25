module

public import FccHP.ScaleCost

/-! Replace the rational comparator thresholds by a fixed integer multiplier, positive divisor and rounding carry. No rounding of the ratio is used. -/
@[expose] public section
namespace FccHP.Scale
open Port (endpoint Fast)
open Program NPComplete.CookLevin Valuation
open Column (reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v : S → ℕ → Bool}

theorem fraction {z : ℚ} (h : 0 < z) : ∃ a b : ℕ, 0 < b ∧ z = (a : ℚ) / b := by
  refine ⟨z.num.toNat,z.den,z.den_pos,?_⟩
  have e : (z.num.toNat : ℚ) = z.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h.le)
  rw [e,Rat.num_div_den]

theorem ceil (a n : ℕ) (h : 0 < B) :
    ⌈(a : ℚ) / B * n⌉₊ = (a*n+(B-1))/B := by
  have z (k : ℕ) : ⌈(a : ℚ) / B * n⌉₊ ≤ k ↔ (a*n+(B-1))/B ≤ k := by
    rw [Nat.ceil_le,div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast h),
      Nat.div_le_iff_le_mul h]
    norm_cast
    omega
  exact le_antisymm ((z _).mpr le_rfl) ((z _).mp le_rfl)

theorem floor (a n : ℕ) (h : 0 < B) :
    ⌊(a : ℚ) / B * n⌋₊ = (a*n+0)/B := by
  have z (k : ℕ) : k ≤ ⌊(a : ℚ) / B * n⌋₊ ↔ k ≤ (a*n+0)/B := by
    rw [Nat.le_floor_iff (by positivity),div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast h),
      Nat.le_div_iff_mul_le h,add_zero]
    norm_cast
  exact le_antisymm ((z _).mp le_rfl) ((z _).mpr le_rfl)

theorem constants (d : Threshold.Mode) {R : ℚ} (h : 1 < R) (i : ℕ) :
    ∃ a b c : ℕ, 0 < b ∧ ∀ n, threshold d R n i = (a*n+c)/b := by
  have hz : 0 < R^i := pow_pos (zero_lt_one.trans h) _
  cases d with
  | maximize =>
    obtain ⟨a,b,u,e⟩ := fraction hz
    refine ⟨a,b,b-1,u,fun n => ?_⟩
    rw [threshold,e,ceil _ _ u]
  | minimize =>
    obtain ⟨a,b,u,e⟩ := fraction (inv_pos.mpr hz)
    refine ⟨a,b,0,u,fun n => ?_⟩
    rw [threshold,div_eq_inv_mul,e,floor _ _ u]

end FccHP.Scale
