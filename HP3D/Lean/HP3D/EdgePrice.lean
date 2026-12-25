module

public import HP3D.NetPrice

/-! Explicit conditional prices for both same-face directions, all opposite edges and bypass. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

open Way
variable (L : Limit)

def edgePrice (r : Rates) (i : Bool) :=
  let p := pairCost firstD wall r
  2 * (tripleCost firstD firstD wall r i +
    tripleCost (lead true) (lead true) wall r i +
    tripleCost (lead true) firstD wall r i +
    tripleCost Release.longStart Release.longStart wall r i) +
      p i * (2 * p i + p (!i))

theorem vertical_prices :
    prob L mainV = Sample.neutral (tripleCost firstD firstD wall L.rate) ∧
    prob L extraV = Sample.neutral (tripleCost (lead true) (lead true) wall L.rate) := by
  constructor
  · rw [← triple_prob L 0 0]
    apply prob_iff
    filter_upwards [below.combine below] with z e
    unfold mainV meet candidate
    rw [e]; rfl
  rw [← triple_prob L 0 0]
  apply prob_iff
  filter_upwards [below.combine below] with z e
  have h : F₁ (below.go z) ↔ F (below.go z) ∧ S (below.go z) := F₁_iff
  change F₁ z ∧ (F (below.go z) ∧ B (below.go (below.go z))) ∧ S (below.go z) ↔
    F₁ z ∧ F₁ (below.go z) ∧ B ((below.join below).go z)
  rw [e,h]
  tauto

theorem diagonal_prices :
    prob L shortD = Sample.neutral (tripleCost (lead true) firstD wall L.rate) ∧
    prob L longD = Sample.neutral (tripleCost Release.longStart Release.longStart wall L.rate) := by
  constructor
  · rw [← triple_prob L (-1) (-1)]
    apply prob_iff
    filter_upwards [slant.combine below] with z e
    unfold shortD meet candidate
    rw [e]; rfl
  rw [← triple_prob L (-1) (-1)]
  apply prob_iff
  filter_upwards [slant.combine below] with z e
  change FL z ∧ (F (slant.go z) ∧ B (below.go (slant.go z))) ∧ FL (slant.go z) ↔
    FL z ∧ FL (slant.go z) ∧ B ((slant.join below).go z)
  rw [e]
  exact ⟨fun h => ⟨h.1,h.2.2,h.2.1.2⟩,fun h => ⟨h.1,⟨(FL_info h.2.1).1,h.2.2⟩,h.2.1⟩⟩

theorem edge_price : edgeBonus L = Sample.neutral (edgePrice L.rate) := by
  have c : candidate = meet below (sees firstD) (sees wall) := rfl
  rw [edgeBonus,(vertical_prices L).1,(vertical_prices L).2,
    (diagonal_prices L).1,(diagonal_prices L).2,c,far_pair,far_pair,far_pair]
  simp only [edgePrice,Sample.neutral,switch,show flat ≠ high by decide,
    show tilt ≠ high by decide,ite_false,ite_true,Bool.not_true,Bool.not_false]
  ring

def bypassPrice (r : Rates) (i : Bool) :=
  9 * pairCost firstD fresh r i + 5 * pairCost (lead true) fresh r i

theorem bypass_price : gross L bypass = Sample.neutral (bypassPrice L.rate) := by
  have c : restrict bypass S = meet (same 1 0) (sees (lead true)) (sees fresh) := by
    funext z
    apply propext
    change (F z ∧ T (below.go z)) ∧ S z ↔ F₁ z ∧ T (below.go z)
    rw [F₁_iff]; tauto
  have e : bypass = meet (same 1 0) (sees firstD) (sees fresh) := rfl
  rw [gross,c,e,pair_prob,pair_prob]
  unfold Sample.neutral bypassPrice
  ring

end Scene
end
end HP3D.Profile
