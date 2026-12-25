module

public import HP3D.EdgePrice

/-! Physical score in terms of the masks used before the final-run, forced-edge and later upgrades. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

def repairPrice (r : Rates) (i : Bool) :=
  edgePrice r i + bypassPrice r i +
    netPrice firstD (lead true) firstD emptyTwo r i +
    netPrice firstD (lead true) (donorMask false) empty r i +
    netPrice firstD (lead true) (donorMask true) empty r i +
    (netPrice (lead true) (lead true) Release.longStart Release.safePos r i -
      2*tripleCost (lead true) Release.longStart Release.safePos r i) - pairPrice r i

theorem price_eq (L : Limit) : Sample.neutral (repairPrice L.rate) =
    edgeBonus L + gross L bypass + net L change - 2*prob L fill -
      Sample.neutral (pairPrice L.rate) := by
  rw [change_net,edge_price,bypass_price,lift_rate,hand_rate,hand_rate,
    ← add_assoc _ _ (net L fill),add_sub_assoc _ (net L fill),fill_price]
  unfold Sample.neutral repairPrice
  ring

theorem price_bound (L : Limit) :
    7 + 2*L.rate positive + Sample.neutral (repairPrice L.rate) + mean L remainder +
      totalMeans L laterPay ≤ 2*L.Q := by
  rw [price_eq]
  linarith only [account L]

theorem repair_bound (L : Limit) :
    7/2 + L.rate positive + Sample.neutral (repairPrice L.rate)/2 ≤ L.Q := by
  have g : 0 ≤ mean L remainder := by
    rw [← const L 0]
    exact compare L (Fixed.const 0) remainder_fixed (Eventually.of_forall remainder_ge)
  linarith only [g,price_bound L,later_nonneg L]

end Scene
end
end HP3D.Profile
