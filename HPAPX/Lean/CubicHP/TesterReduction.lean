module

public import CubicHP.TesterSource

/-! All approximation losses from a distance-sensitive tester to
    a single unrestricted HP fold. This theorem does not assert the
    existence or running time of its external input algorithms. -/
@[expose] public section
namespace CubicHP.Constraint
open Clause

open Threshold

theorem from_tester (R k D H A u v : ℕ) (pv : 0 < v) (vu : v < u) :
    let J := tests A v
    let Q := denominator (32*R) k D H
    let r := parameter Q 36 J
    ∃ γ : Code.Family r, ∀ (W : Type) (I : Instance W) (l m d t e : Fin J → ℕ)
        (T : ∀ i, Tests (l i) (m i) k)
        (C : ∀ i, Codec (d i) (t i)) (restore : ∀ i, Assignment (d i) → W)
        (inputs : ∀ i, Fin (t i) → Fin (m i))
        (E : ∀ i, Edges (formulas T i) (e i)),
      I.ratio A 1 I.seed → Tested I T C restore inputs R u v → (∀ i, (E i).Local D H) →
        (∀ f : Fold (word (compiled T E) γ),
          I.feasible (answer I (compiled T E) (answers T (retrieve C restore inputs) E)
            γ (ready Q 36 J).big f) = true) ∧
        (∀ f : Fold (word (compiled T E) γ), Approx f 1 (2^r) →
          I.ratio u v (answer I (compiled T E) (answers T (retrieve C restore inputs) E)
            γ (ready Q 36 J).big f)) := by
  intro J Q r
  obtain ⟨γ,ok⟩ := guarantee (32*R) k D H A u v pv vu
  refine ⟨γ,?_⟩
  intro W I l m d t e T C restore inputs E seed h localE
  exact ok W I l m e T _ E seed (source I T C restore inputs h) localE

end CubicHP.Constraint
