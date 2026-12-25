module

public import HP3D.CompactFlow
public import HP3D.Halo

/-! Reduction to the two parts of the core comparison on 784 vertices and 2621 arcs. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Compact
open Local.Batch.Quotient
open Local.Batch.Quotient.Trim

def score (t : ℕ → ℝ) := 7/2 + t 2 + Local.Mask.Poly.evaluate t / 8

def witness (L : Limit) := push (graph.flow L)

theorem realization (L : Limit) :
    Flow (witness L) ∧ observe (col (witness L)) = L.stats ∧ score (col (witness L)) ≤ L.Q := by
  have h := law L
  refine ⟨projected h,?_,?_⟩
  · rw [witness,preserved h]
    exact rates L
  rw [witness,preserved h]
  change score (z L) ≤ _
  rw [score]
  linarith only [sheet L]

def Layouts (s : Finset ℕ) := ∀ L : Limit, ∀ i ∈ s, L.Achieves i

def Comparison (s : Finset ℕ) := ∀ (p : ArcId → ℝ), Flow p →
  (∀ i ∈ s, (observe (col p)).offer i < (observe (col p)).target) →
    (observe (col p)).target ≤ score (col p)

def offers : Finset ℕ := Icc 1 37

theorem conclude {s : Finset ℕ} (physical : Layouts s) (certificate : Comparison s) :
    ThreeQuarters := by
  apply after_upper
  apply finish
  intro L
  obtain ⟨flow,eq,bound⟩ := realization L
  have c := certificate _ flow
  rw [eq] at c
  have low := c (fun i hi => lt_of_le_of_lt (physical L i hi) L.shortfall)
  exact (not_lt_of_ge (low.trans bound)) L.shortfall

theorem present : Layouts {33,34} := by
  intro L i h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact L.achieved33
  exact L.achieved34

end Compact
end
end HP3D.Profile
