module

public import HP3D.CompactScanSmall

/-! Integer tests for all vertex comparisons, retaining the match count of each direction. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

abbrev Prices := Fin 66 → Grid
abbrev Coupons := ℕ → Grid

def priceB (B : Prices) (r : Fin 66) : Kernel := unitPrice 1000000000000 (B r)
def priceC (c : Coupons) (i : ℕ) : Kernel := unitPrice 1000000000000 (c i)

def rawW (B : Prices) (loss : Fin 66 → ℤ) (r : Fin 66) (i j : ℕ) :=
  if i < 10 ∧ j < 10 then 800*B r i j+loss r else 0

def rawK (B : Prices) (loss : Fin 66 → ℤ) (r : Fin 66) (i j : ℕ) :=
  rawW B loss r i j+(if i = j then 0 else rawW B loss r j i)

def tests (n : ℕ) (B : Prices) (c : Coupons) (loss : Fin 66 → ℤ) :=
  ∀ i j : Fin n, i ≤ j → ∀ r, 800*scalar 15 (numerator r) (c i.val j.val) ≤
    mult r*rawK B loss r i.val j.val

theorem rawW_cast (B : Prices) (loss : Fin 66 → ℤ) (r : Fin 66) (i j : ℕ) :
    (rawW B loss r i j:ℝ) = 800000000000000 *
      truncate (augmented (priceB B) (1/200) (floorPrice 1000000000000 loss) r) i j := by
  unfold rawW truncate
  split
  · norm_num [augmented,priceB,unitPrice,floorPrice]
    ring
  simp

theorem rawK_cast (B : Prices) (loss : Fin 66 → ℤ) (r : Fin 66) (i j : ℕ) :
    (rawK B loss r i j:ℝ) = 800000000000000 *
      vertexCharge (priceB B) (1/200) (floorPrice 1000000000000 loss) r i j := by
  unfold rawK vertexCharge foldPair
  split <;> simp [rawW_cast,mul_add]

theorem contract_cast (c : Coupons) (r : Fin 66) (i j : ℕ) :
    (scalar 15 (numerator r) (c i j):ℝ) =
      count (skip r)*1000000000000*contract 15 (vertex r) (priceC c i j) := by
  rw [scalar_cast,contract,mul_sum]
  apply sum_congr rfl
  intro k _
  change (numerator r k:ℝ) * c i j k =
    count (skip r)*1000000000000*(((numerator r k:ℝ)/count (skip r))*
      ((c i j k:ℝ)/1000000000000))
  have h := count_pos (skip r)
  field_simp

theorem compare_prices {n : ℕ} {B : Prices} {c : Coupons} {loss : Fin 66 → ℤ}
    (h : tests n B c loss) (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n)
    (l : i ≤ j) (r : Fin 66) :
    contract 15 (vertex r) (priceC c i j) ≤
      vertexCharge (priceB B) (1/200) (floorPrice 1000000000000 loss) r i j := by
  have a : 800*(scalar 15 (numerator r) (c i j):ℝ) ≤ (mult r:ℝ)*rawK B loss r i j := by
    exact_mod_cast h ⟨i,hi⟩ ⟨j,hj⟩ l r
  rw [contract_cast,mult_cast,rawK_cast] at a
  apply le_of_mul_le_mul_left _ (count_pos (skip r))
  linarith only [a]

end Scan

end
end HP3D.Profile.Compact
