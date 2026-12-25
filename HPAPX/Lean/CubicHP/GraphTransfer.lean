module

public import CubicHP.PackingLoss

/-! One code family works for all graphs, all comparison packings,
    and every sufficiently good unrestricted fold of the compiled word. -/
@[expose] public section
namespace CubicHP.Graph

open Code
variable {g r Δ a : ℕ}

theorem transfer (G : Graph g) (γ : Family r) (big : 4096 ≤ r) (expand : ImageBound γ)
    (size : 2^(2*r) ≤ g) (deg : G.degreeBound Δ) (f : Fold (G.codedWord γ))
    (allow : a ≤ 2) (near : Approx f a (2^r)) :
    G.Packing (G.decodeWord γ big f) ∧
    ∀ p, G.Packing p → 2^r*(g-(G.decodeWord γ big f).card) ≤
      lossFactor Δ r*(g + 2^r*(g-p.card)) := by
  obtain ⟨valid,loss⟩ := G.coded_recovery γ big expand deg f
  refine ⟨valid,fun p pack => ?_⟩
  have pos := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) (packets_min r g)
  exact (packed_bound pos (G.fold_loss γ big size allow near pack) loss).trans
    (poly_bound big _ _ _)

end CubicHP.Graph
namespace CubicHP.Code

theorem transfer_exists {r : ℕ} (big : 4096 ≤ r) :
    ∃ γ : Family r, ∀ (g : ℕ) (G : Graph g) (Δ : ℕ), 2^(2*r) ≤ g → G.degreeBound Δ →
      ∀ (f : Fold (G.codedWord γ)) (a : ℕ), a ≤ 2 → Approx f a (2^r) →
        G.Packing (G.decodeWord γ big f) ∧
        ∀ p, G.Packing p → 2^r*(g-(G.decodeWord γ big f).card) ≤
          Graph.lossFactor Δ r*(g + 2^r*(g-p.card)) := by
  obtain ⟨γ,expand⟩ := family_exists big
  exact ⟨γ,fun _ G _ size deg f _ => G.transfer γ big expand size deg f⟩

end CubicHP.Code
