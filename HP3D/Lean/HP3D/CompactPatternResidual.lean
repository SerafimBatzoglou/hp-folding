module

public import HP3D.CompactPatternPair

/-! Extract common directions from every scan pattern and bound the remainder by individual prices. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Pattern
open HP3D.Profile.Compact.Scan
def residual (k : ℕ) (T d : Kernel) (x : ℕ → ℝ) (j : ℕ) :=
  x j-contract k (average T x) (fun a => d a j)

def directional (d L : Kernel) (i a : ℕ) := contract 15 (d a) (L i)

theorem split (k : ℕ) (T d L : Kernel) (x : ℕ → ℝ) (i : ℕ) :
    contract 15 (residual k T d x) (L i) =
      contract 15 x (L i)-contract k (average T x) (directional d L i) := by
  simp only [contract,residual,directional,sub_mul,sum_sub_distrib,sum_mul,mul_sum]
  rw [sum_comm (s:=range 15) (t:=range k)]
  simp only [mul_assoc]

abbrev Offers := Fin 67 → ℕ → ℝ

def Individual (k : ℕ) (T d L : Kernel) (e : Offers) :=
  ∀ i < 10, ∀ r, e r i ≤ contract 15 (residual k T d (pattern r)) (L i)

theorem individual {k : ℕ} {T d L : Kernel} {e : Offers}
    {z : ℕ → ℝ} {α : Fin 67 → ℝ} (w : Decomposition z α)
    (h : Individual k T d L e) (i : ℕ) (hi : i < 10) :
    contract k (average T (dev z)) (directional d L i) + ∑ r, α r*e r i ≤
      contract 15 (dev z) (L i) := by
  have a := sum_le_sum (s:=univ) fun r _ => mul_le_mul_of_nonneg_left (h i hi r) (w.nonneg r)
  simp only [split,mul_sub,sum_sub_distrib,weighted w] at a
  have b : ∑ r, α r*contract 15 (pattern r) (L i) = contract 15 (dev z) (L i) :=
    mix _ w.deviations
  rw [b] at a
  linarith only [a]

end Pattern
end
end HP3D.Profile.Compact
