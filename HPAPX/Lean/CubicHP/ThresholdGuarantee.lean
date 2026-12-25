module

public import CubicHP.ThresholdReduction

/-! Pointwise reduction, assuming the threshold graphs and witness
    maps. The existential family depends only on the fixed constants. -/
@[expose] public section
namespace CubicHP.Threshold

open Code

theorem guarantee (q Δ A u v : ℕ) (pv : 0 < v) (vu : v < u) :
    let J := tests A v
    let r := parameter q Δ J
    ∃ γ : Family r, ∀ (W : Type) (D : Instance W) (s : Fin J → ℕ)
        (G : ∀ i, Graph (s i)) (recover : ∀ i, Finset (EdgeTriple (s i)) → W),
      D.ratio A 1 D.seed → Source D G recover q Δ u v →
        (∀ f : Fold (word G γ),
          D.feasible (answer D G recover γ (ready q Δ J).big f) = true) ∧
        (∀ f : Fold (word G γ), Approx f 1 (2^r) →
          D.ratio u v (answer D G recover γ (ready q Δ J).big f)) := by
  intro J r
  have h : Ready q Δ J r := ready q Δ J
  obtain ⟨γ,expand⟩ := family_exists h.big
  refine ⟨γ,fun W D s G recov seed src => ⟨?_,?_⟩⟩
  · exact fun _ => D.feasible_select seed.1 _
  · exact fun f near => transfer D G recov γ h expand pv vu seed le_rfl src f (by decide) near

end CubicHP.Threshold
