module

public import CubicHP.ExpansionLoss

/-! The single emitted binary word, with the numerical choices from
    LOCAL_CODES. The only coding hypothesis in the main bound is the
    image size of each supplied map on small sets. -/
@[expose] public section
namespace CubicHP.Graph
open Code
variable {g r Δ : ℕ} (G : Graph g) (γ : Family r)

def codedWord := G.word (G.names γ)

theorem coded_length (h : 4096 ≤ r) :
    (G.codedWord γ).length ≤
      1 + 6*g*Spell.perStrand g (K (r^4)*(2^(2*r) + 6*g)) := by
  refine (G.length_bound (G.names γ)).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
  have mono (x y : ℕ) (le : x ≤ y) : Spell.perStrand g x ≤ Spell.perStrand g y := by
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 78 (Nat.add_le_add_right le 1))
      (Nat.mul_le_mul_left 10000 (Nat.add_le_add_right (Nat.add_le_add_left le g) 10))) 1
  exact mono _ _ (Nat.mul_le_mul_left _ (packets_max h g))

theorem coded_h :
    g * (K (r^4)*packets r g) ≤ (hs (G.codedWord γ)).card ∧
    (hs (G.codedWord γ)).card ≤ 1000*g*(K (r^4)*packets r g) :=
  G.h_bounds (G.names γ) (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) (packets_min r g))

theorem coded_flags (h : 4096 ≤ r) (expand : ImageBound γ)
    (deg : G.degreeBound Δ) (f : Fold (G.codedWord γ)) :
    ∃ flags, G.Separates (G.names γ) (Nat.pow_pos (by omega : 0 < r)) f flags ∧
      2^r * flags.card ≤ 192 * Δ * g * packets r g :=
  (G.names_chain h (expand.valid h)).flags _ f deg

def decodeWord (h : 4096 ≤ r) (f : Fold (G.codedWord γ)) :=
  G.recover (G.names γ) (Nat.pow_pos (by omega : 0 < r)) f

theorem coded_recovery (h : 4096 ≤ r) (expand : ImageBound γ)
    (deg : G.degreeBound Δ) (f : Fold (G.codedWord γ)) :
    G.Packing (G.decodeWord γ h f) ∧
    2^r * (packets r g * (g - (G.decodeWord γ h f).card)) ≤
      2^r * (10^37 * (K (r^4))^6 * (f.deficit+g)) + 192 * Δ * g * packets r g :=
  (G.names_chain h (expand.valid h)).recovery (Nat.pow_pos (by omega : 0 < r)) f deg

end CubicHP.Graph
