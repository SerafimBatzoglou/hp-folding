module

public import HP3D.CompactScanSimplex

/-! Reduce to 66 directions only when the run constraints are unused. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

/-- The smaller price table omits 0222, which occurs at index 3. -/
def skip (i : Fin 66) : Fin 67 := (3 : Fin 67).succAbove i

def vertex (i : Fin 66) (k : ℕ) := pattern (skip i) k

theorem split_neutral {k : ℕ} (h : k < 15) :
    2*pattern 3 k = vertex 38 k + vertex 44 k := by
  have e : ∀ l : Fin 15, 2*entry 3 l.val = entry 39 l.val + entry 45 l.val :=
    by decide +kernel
  have q (j : Fin 67) (t : entry j.val 0 = 1) : count j = 1 := by
    simp [count,t]
  have a := q 3 (by decide +kernel)
  have b := q 39 (by decide +kernel)
  have c := q 45 (by decide +kernel)
  rw [vertex,vertex,show skip 38 = 39 by decide +kernel,show skip 44 = 45 by decide +kernel]
  simp only [pattern,a,b,c,div_one]
  change 2*(entry 3 k:ℝ) = entry 39 k + entry 45 k
  exact_mod_cast e ⟨k,h⟩

def move (α : Fin 67 → ℝ) (i : Fin 66) :=
  α (skip i)+(if i = 38 then α 3/2 else 0)+(if i = 44 then α 3/2 else 0)

theorem move_eval (α : Fin 67 → ℝ) (f : Fin 67 → ℝ)
    (h : 2*f 3 = f (skip 38) + f (skip 44)) :
    ∑ i, move α i*f (skip i) = ∑ i, α i*f i := by
  rw [Fin.sum_univ_succAbove (fun i => α i*f i) 3]
  simp only [move,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  change (∑ i, α (skip i)*f (skip i)) + α 3/2*f (skip 38) + α 3/2*f (skip 44) =
    α 3*f 3 + ∑ i, α (skip i)*f (skip i)
  linear_combination -(α 3/2)*h

structure VertexWeights (z : ℕ → ℝ) (β : Fin 66 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ β i
  total : ∑ i, β i = z 4
  deviations : ∀ k < 15, ∑ i, β i*vertex i k = dev z k

theorem vertex_weights {p : ArcId → ℝ} (h : Flow p) :
    ∃ β, VertexWeights (col p) β := by
  obtain ⟨α,t⟩ := decomposition h
  refine ⟨move α,?_,?_,?_⟩
  · intro i
    unfold move
    have a := t.nonneg (skip i)
    have b := t.nonneg 3
    split_ifs <;> positivity
  · rw [← t.total]
    simpa only [mul_one] using move_eval α (fun _ => 1) (by norm_num)
  · intro k q
    exact (move_eval α (fun i => pattern i k) (split_neutral q)).trans (t.deviations k q)

end Scan

end
end HP3D.Profile.Compact
