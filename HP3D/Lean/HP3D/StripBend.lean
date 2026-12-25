module

public import HP3D.StripSpan

/-! Reserve the horizontal parts of the two exterior rails and continue them away from the strip after the bend. Only the two adjacent levels are used. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Bend
def lane (x t z : ℤ) := {p : Cell |
  (p 2=z ∨ p 2=z+1) ∧ min x t ≤ p 0 ∧ p 0 ≤ max x t ∧
    p 1 ≤ 0 ∧ (p 1=0 ∨ p 0=t)}

variable {x t z u : ℤ} {n k : ℕ}

theorem axis (x z : ℤ) : Step (pt x 0 z) (pt x 0 (z+1)) := by
  rw [step_delta]
  simp
  decide

theorem start (x t z : ℤ) : pt x 0 z ∈ lane x t z := by simp [lane]
theorem last (x t z : ℤ) : pt x 0 (z+1) ∈ lane x t z := by simp [lane]

theorem outward (t z : ℤ) (h : 0 < n) :
    Wire (lane t t z) (pt t 0 z) (pt t 0 (z+1)) n 3 := by
  have p : Ports (pt t 0 z) (pt t 0 (z+1)) (pt 0 (-1) 0) :=
    ⟨by unfold Step Adj; decide,axis t z,
      .inr (by rw [step_delta]; simp; decide),ray_apart 2 (by simp) rfl⟩
  apply (p.connect n h).mono _ le_rfl
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩) <;> simp [lane,ray]

def Next (x t u : ℤ) := (u=x+1 ∧ u ≤ t) ∨ (u=x-1 ∧ t ≤ u)

theorem shorter (h : Next x t u) :
    lane u t z ⊆ {v | v ∈ lane x t z ∧ v≠pt x 0 z ∧ v≠pt x 0 (z+1)} := by
  intro v e
  have j : v 0 ≠ x := by unfold Next at h; simp only [lane,Set.mem_ofPred_eq] at e; omega
  refine ⟨?_,fun a => j (congrFun a 0),fun a => j (congrFun a 0)⟩
  unfold Next at h
  simp only [lane,Set.mem_ofPred_eq] at e ⊢
  omega

theorem entry (h : Next x t u) (z : ℤ) : Step (pt x 0 z) (pt u 0 z) := by
  rw [step_delta]
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp <;> decide

theorem peel (h : Next x t u)
    (v : Wire (lane u t z) (pt u 0 z) (pt u 0 (z+1)) n k) :
    Span (lane x t z) (pt x 0 z) (pt x 0 (z+1)) (pt u 0 z) (pt u 0 (z+1)) n k :=
  ⟨entry h _,(entry h _).symm,step_ne (axis ..),start ..,last ..,
    v.mono (shorter h) le_rfl⟩

theorem pair (h : Next x t u) :
    Span (lane x t z) (pt x 0 z) (pt x 0 (z+1))
      (pt u 0 (if x<u then z else z+1)) (pt u 0 (if x<u then z else z+1)) 0 k := by
  apply Span.single _ _ (step_ne (axis ..)) (start ..) (last ..)
  · split
    · exact (shorter h (start ..)).1
    exact (shorter h (last ..)).1
  · rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rw [step_delta] <;> simp [show ¬ x < x-1 by omega] <;> decide
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rw [step_delta] <;> simp [show ¬ x < x-1 by omega] <;> decide

theorem reach (x t z : ℤ) (b : x-(k:ℤ) ≤ t ∧ t ≤ x+k) (g : 0 < n) :
    Wire (lane x t z) (pt x 0 z) (pt x 0 (z+1)) n (2*k+3) := by
  induction k generalizing x n with
  | zero =>
    obtain rfl : x=t := by omega
    exact outward _ _ g
  | succ k ih =>
    by_cases y : x=t
    · subst x
      exact (outward t z g).mono (Set.Subset.refl _) (by omega)
    let u := if x<t then x+1 else x-1
    have e : Next x t u := by unfold Next u; split <;> omega
    have a : u-(k:ℤ) ≤ t ∧ t ≤ u+k := by unfold Next at e; omega
    match n with
    | 0 => omega
    | 1 =>
      exact (Wire.edge (axis ..) (step_ne (axis ..))).mono
        (Set.insert_subset (start ..) (Set.singleton_subset_iff.mpr (last ..))) (by omega)
    | 2 => exact (pair (k:=0) e).wire.mono (Set.Subset.refl _) (by omega)
    | m+3 =>
      exact (peel e (ih u a (n:=m+1) (by omega))).wire.mono (Set.Subset.refl _) (by omega)

end Bend

end HP3D.Profile.Runs.Strip
