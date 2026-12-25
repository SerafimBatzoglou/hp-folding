module

public import CubicHP.FiniteMaps

/-! The same family works for all graphs and arbitrary folds chosen
    after the word is known. The existence proof is nonalgorithmic. -/
@[expose] public section
namespace CubicHP.Code
variable {r : ℕ}

theorem family_exists (h : 4096 ≤ r) : ∃ γ : Family r, ImageBound γ := by
  have one (i : ℕ) :
      ∃ γ : Alphabet r (i+1) × Fin (ports r i) → Alphabet r i,
        ∀ s : Finset (Alphabet r (i+1)), s.card ≤ 2^(20*scale r i) →
          s.card * (ports r i - 20*scale r i*(bits r (i+1)-1)) ≤
            ((s ×ˢ Finset.univ).image γ).card := by
    have big := h.trans (scale_le r i)
    have next := h.trans (scale_le r (i+1))
    exact map_exists (u := bits r (i+1)) (t := 2*scale r i)
      (Nat.pow_pos (by omega : 0 < scale r (i+1))) (by omega) (symbol_bits big)
  choose γ ok using one
  exact ⟨γ,ok⟩

theorem local_codes (h : 4096 ≤ r) :
    ∃ γ : Family r, ∀ (g : ℕ) (G : Graph g) (Δ : ℕ), G.degreeBound Δ →
      ∀ f : Fold (G.codedWord γ),
        ∃ flags, G.Separates (G.names γ) (Nat.pow_pos (by omega : 0 < r)) f flags ∧
          2^r * flags.card ≤ 192 * Δ * g * packets r g := by
  obtain ⟨γ,expand⟩ := family_exists h
  exact ⟨γ,fun _ G _ => G.coded_flags γ h expand⟩

theorem recovery_exists (h : 4096 ≤ r) :
    ∃ γ : Family r, ∀ (g : ℕ) (G : Graph g) (Δ : ℕ), G.degreeBound Δ →
      ∀ f : Fold (G.codedWord γ), G.Packing (G.decodeWord γ h f) ∧
        2^r * (packets r g * (g - (G.decodeWord γ h f).card)) ≤
          2^r * (10^37 * (K (r^4))^6 * (f.deficit+g)) + 192 * Δ * g * packets r g := by
  obtain ⟨γ,expand⟩ := family_exists h
  exact ⟨γ,fun _ G _ => G.coded_recovery γ h expand⟩

end CubicHP.Code
