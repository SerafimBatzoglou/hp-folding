module

public import HP3D.CompactScanQuadratic

/-! Certify a lower price for every interaction of the signed patterns by integer comparisons. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

def numerator (i : Fin 66) (j : ℕ) : ℤ := entry (skip i).val j

def signedPart (i : Fin 66) (j : ℕ) : ℤ :=
  if j < 9 then numerator i j else
    max (if j < 15 then numerator i j else -numerator i (j-6)) 0

def mult (i : Fin 66) := numerator i 0

theorem mult_cast (i : Fin 66) : (mult i:ℝ) = count (skip i) := rfl

theorem signed_cast (i : Fin 66) (j : ℕ) :
    (signedPart i j:ℝ) = positive i j * count (skip i) := by
  have h := count_pos (skip i)
  have a (k : ℕ) : vertex i k * count (skip i) = (numerator i k:ℝ) :=
    div_mul_cancel₀ _ h.ne'
  unfold signedPart positive
  split
  · exact (a _).symm
  rw [max_mul_of_nonneg _ _ h.le,zero_mul,mul_assoc,a]
  unfold polarity axis
  split <;> norm_cast <;> simp

def scalar (n : ℕ) (x y : ℕ → ℤ) : ℤ :=
  match n with
  | 0 => 0
  | m+1 => scalar m x y + if x m = 0 then 0 else x m*y m

theorem scalar_cast (n : ℕ) (x y : ℕ → ℤ) :
    (scalar n x y:ℝ) = ∑ k ∈ range n, (x k:ℝ)*y k := by
  induction n with
  | zero => simp [scalar]
  | succ n ih =>
    rw [scalar,sum_range_succ,Int.cast_add,ih]
    split
    · simp_all only [Int.cast_zero,zero_mul]
    rw [Int.cast_mul]

abbrev Grid := ℕ → ℕ → ℤ
def valueAt (G : Grid) (i j : Fin 66) : ℤ :=
  scalar 21 (signedPart i) (fun k => scalar 21 (signedPart j) (G k))

theorem value_cast (G : Grid) (i j : Fin 66) :
    (valueAt G i j:ℝ) = cross 21 (fun k l => G k l) (positive i) (positive j) *
      count (skip i)*count (skip j) := by
  unfold valueAt cross
  simp only [scalar_cast,signed_cast,mul_sum,sum_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

def estimates (G : Grid) (loss : Fin 66 → ℤ) :=
  ∀ i, loss i ≤ 0 ∧ ∀ j, loss i*mult i*mult j ≤ 4*valueAt G i j

def floorPrice (s : ℝ) (loss : Fin 66 → ℤ) (i : Fin 66) := (loss i:ℝ)/(4*s)
def unitPrice (s : ℝ) (G : Grid) : Kernel := fun k l => (G k l:ℝ)/s

theorem paired {G : Grid} {loss : Fin 66 → ℤ} (h : estimates G loss)
    {s : ℝ} (p : 0 < s) (i j : Fin 66) :
    floorPrice s loss i ≤ cross 21 (unitPrice s G) (positive i) (positive j) := by
  have a : (loss i:ℝ)*mult i*mult j ≤ 4*valueAt G i j := by exact_mod_cast (h i).2 j
  rw [mult_cast,mult_cast,value_cast] at a
  have b : (loss i:ℝ) ≤ 4*cross 21 (fun k l => G k l) (positive i) (positive j) := by
    apply le_of_mul_le_mul_right _ (count_pos (skip i))
    apply le_of_mul_le_mul_right _ (count_pos (skip j))
    linarith only [a]
  have e : cross 21 (unitPrice s G) (positive i) (positive j) * s =
      cross 21 (fun k l => G k l) (positive i) (positive j) := by
    simp only [cross,unitPrice,sum_mul,mul_assoc,div_mul_cancel₀ _ p.ne']
  unfold floorPrice
  rw [div_le_iff₀ (by positivity),mul_comm 4 s,← mul_assoc,e,mul_comm]
  exact b

end Scan

end
end HP3D.Profile.Compact
