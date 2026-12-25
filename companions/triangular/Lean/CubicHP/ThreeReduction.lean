module

public import CubicHP.LocalExpansion

/-! A pointwise certificate taking ordinary three-literal formulas
    and per-variable expanders as the two explicit source inputs. -/
@[expose] public section
namespace CubicHP.Clause

open Threshold
def splitFamily {J : ℕ} {l m e : Fin J → ℕ}
    (F : ∀ i, Formula (l i) (m i)) (E : ∀ i, Edges (F i) (e i)) :=
  fun i => (E i).splitFormula

theorem three_guarantee (q D H A u v : ℕ) (pv : 0 < v) (vu : v < u) :
    let J := tests A v
    let B := 1+6*D
    let Q := 4032*(B*q*(1+H))*B
    let r := parameter Q 36 J
    ∃ γ : Code.Family r, ∀ (W : Type) (I : Instance W) (l m e : Fin J → ℕ)
        (F : ∀ i, Formula (l i) (m i)) (recover : ∀ i, Assignment (m i) → W)
        (E : ∀ i, Edges (F i) (e i)),
      I.ratio A 1 I.seed → ThreeSource I F recover q u v → (∀ i, (E i).Local D H) →
        (∀ f : Fold (word (graphs (splitFamily F E)) γ),
          I.feasible (answer I (graphs (splitFamily F E))
            (extract (splitFamily F E) (unsplit F recover)) γ (ready Q 36 J).big f) = true) ∧
        (∀ f : Fold (word (graphs (splitFamily F E)) γ), Approx f 1 (2^r) →
          I.ratio u v (answer I (graphs (splitFamily F E))
            (extract (splitFamily F E) (unsplit F recover)) γ (ready Q 36 J).big f)) := by
  intro J B Q r
  obtain ⟨γ,ok⟩ := guarantee (B*q*(1+H)) B A u v pv vu
  refine ⟨γ,?_⟩
  intro W I l m e F recover E seed src localE
  exact ok W I _ _ (splitFamily F E) (unsplit F recover) seed
    (split_source I F recover E (fun i => (localE i).expands) src)

end CubicHP.Clause
