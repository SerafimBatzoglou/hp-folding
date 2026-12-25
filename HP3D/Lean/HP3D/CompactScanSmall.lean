module

public import HP3D.CompactScanCharge
public import HP3D.CompactScanPrice

/-! Combine the three graph tables, pattern comparisons and cubic remainder for the small-match case. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

def linearPart (p d : ℕ → ℝ) (L : Kernel) :=
  ∑ i ∈ range 10, p i*contract 15 d (L i)

def estimate (n : ℕ) (p d : ℕ → ℝ) (C : ℝ) (D L H : Kernel) :=
  C + triangle n p D + linearPart p d L + cross 15 H d d

/-- The matrix L here includes the mean subtraction if the extra coordinate is used.
The corresponding payment is then in column ten of D. -/
structure VertexTests (n : ℕ) (p z : ℕ → ℝ) (η C : ℝ) (D L H A : Kernel)
    (b : Fin 66 → Kernel) (c : ℕ → Kernel) (s : ℝ) (G : Grid) (loss : Fin 66 → ℤ) : Prop where
  size : 10 ≤ n
  pos : ∀ i < n, 0 ≤ p i
  total : ∑ i ∈ range 10, p i = 1
  cap : z 4 ≤ η
  scale : 0 < s
  prices : estimates G loss
  matrix : ∀ k < 21, ∀ l < 21, unitPrice s G k l ≤ signedMatrix (sym H) k l
  linear : ∀ i < 10, ∀ r, contract 10 p (b r i) ≤ contract 15 (vertex r) (L i)
  graph : ∀ i < n, ∀ j < n, i ≤ j → A i j ≤ D i j + contract 15 (dev z) (c i j)
  comparisons : ∀ i < n, ∀ j < n, i ≤ j → ∀ r,
    contract 15 (vertex r) (c i j) ≤ vertexCharge b η (floorPrice s loss) r i j
  cubic : 0 ≤ C + triangle n p A

variable {n : ℕ} {p z : ℕ → ℝ} {η C s : ℝ} {D L H A : Kernel}
  {b : Fin 66 → Kernel} {c : ℕ → Kernel} {G : Grid} {loss : Fin 66 → ℤ}

theorem linear_bound {β : Fin 66 → ℝ} (w : VertexWeights z β)
    (t : VertexTests n p z η C D L H A b c s G loss) :
    (∑ i ∈ range 10, p i * ∑ r, β r*contract 10 p (b r i)) ≤ linearPart p (dev z) L := by
  apply sum_le_sum
  intro i hi
  have h := mem_range.mp hi
  apply mul_le_mul_of_nonneg_left _ (t.pos i (lt_of_lt_of_le h t.size))
  unfold contract
  rw [← mix (L i) w.deviations]
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (t.linear i h r) (w.nonneg r)

theorem small_match {P : ArcId → ℝ} (f : Flow P)
    (t : VertexTests n p (col P) η C D L H A b c s G loss) :
    0 ≤ estimate n p (dev (col P)) C D L H := by
  obtain ⟨β,w⟩ := vertex_weights f
  have neg (i : Fin 66) : floorPrice s loss i ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (t.prices i).1)
      (mul_nonneg (by norm_num) t.scale.le)
  have h := vertex_term w t.cap H (unitPrice s G) (floorPrice s loss)
    t.matrix neg (paired t.prices t.scale)
  have k := linear_bound w t
  apply final_comparison (α:=β) (D:=D) (K:=vertexCharge b η (floorPrice s loss)) t.pos t.cubic
  · intro i hi j hj u
    exact vertex_price w (t.graph i hi j hj u) (t.comparisons i hi j hj u)
  rw [split_charge t.size β p t.total]
  unfold estimate
  linarith only [k,h]

end Scan

end
end HP3D.Profile.Compact
