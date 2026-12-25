module

public import HP3D.RunRate

/-! Evaluate the additional cross-face products, averaging the two directions of each edge. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Run

open Way

theorem splitRegular : Split regular anchor double := by
  filter_upwards [exclusions] with z e
  exact ⟨Iff.rfl,e.1⟩

theorem splitAny : Split anyTest regular first := by
  filter_upwards [exclusions] with z e
  exact ⟨Iff.rfl,fun a b => e.2 a b.1⟩

theorem splitStrong : Split strong (meet (other flat) anchor anyTest)
    (meet (other flat) first regular) := by
  filter_upwards [exclusions] with z e
  exact ⟨Iff.rfl,fun a b => e.2 (.inl a.1) b.1.1⟩

def mixed (z : Scene) := meet (other high) anchor first z ∨ meet (other high) first anchor z

theorem splitHigh : Split highTest (meet (other high) anchor anchor) mixed := by
  filter_upwards [exclusions,(other high).via exclusions] with z u v
  refine ⟨Iff.rfl,fun a b => ?_⟩
  rcases b with b|b
  · exact v.2 (.inl a.2) b.2.1
  exact u.2 (.inl a.1) b.1.1

theorem splitMixed : Split mixed (meet (other high) anchor first) (meet (other high) first anchor) := by
  filter_upwards [exclusions] with z e
  exact ⟨Iff.rfl,fun a b => e.2 (.inl a.1) b.1.1⟩

def sidePrice (r : Rates) (i : Bool) :=
  let a := pairCost trailing fresh r
  let b := pairCost middle more r
  let c := pairCost firstD Release.safePos r
  a i * (a i + b i + c i) + c i * (a i + b i) +
    b i * (a i + b i + c i)/2 +
    a i * a (!i) + a i * c (!i) + c i * a (!i)

theorem side_price (L : Limit) : sideBonus L = Sample.neutral (sidePrice L.rate) := by
  rw [sideBonus,splitStrong.count L,weak,splitHigh.count L,splitMixed.count L,
    (splitAny.target (other flat) anchor).count L,
    (splitAny.target (other flat) double).count L,
    (splitRegular.target (other flat) anchor).count L,
    (splitRegular.target (other flat) double).count L,
    (splitRegular.target (other flat) first).count L]
  unfold anchor double first Late Mid More T F Y
  simp only [far_pair,sidePrice,Sample.neutral,switch,show flat ≠ high by decide,
    ite_false,ite_true,Bool.not_true,Bool.not_false]
  ring

def forcedPrice (r : Rates) (i : Bool) := repairPrice r i + samePrice r i + sidePrice r i

theorem price (L : Limit) : Sample.neutral (forcedPrice L.rate) =
    Sample.neutral (repairPrice L.rate) + sameBonus L + sideBonus L := by
  rw [same_price,side_price]
  unfold Sample.neutral forcedPrice
  ring

theorem forced_score (L : Limit) :
    7 + 2*L.rate positive + Sample.neutral (forcedPrice L.rate) + mean L remainder ≤ 2*L.Q := by
  rw [price]
  linarith only [score L]

end Run
end Scene
end
end HP3D.Profile
