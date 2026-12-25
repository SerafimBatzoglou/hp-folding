module

public import HP3D.EvenRates

/-! All five-unit credits available before transfer, side and shifted-bypass changes. A single endpoint predicate is used for subsequent accounting. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace EvenRun
open Run Terminal Trade

def older (z : Scene) := Isolated.pattern z ∨ claimed z
def maximal (z : Scene) := event z ∨ older z
def charge (z : Scene) := Trade.demand z + 5*flag maximal z
def price (r : Rates) (i : Bool) := Isolated.price r i + 5*totalRate r i

theorem partition : Split maximal event older := by
  filter_upwards [sound,usable] with z a b
  refine ⟨Iff.rfl,?_⟩
  rintro ⟨c,g,h⟩ y
  obtain ⟨_,n,m⟩ := b _ (a _ g h)
  exact y.elim m n

theorem sufficient : ∀ᶠ z in bulk, maximal z → Trade.surplus z := by
  filter_upwards [sound,usable,Isolated.usable,enough] with z a b e d h
  rcases h with ⟨c,g,h⟩|h|h
  · exact (b _ (a _ g h)).1
  · exact (e h).1
  exact d h

theorem charged : ∀ᶠ z in bulk, charge z ≤ Trade.income z := by
  filter_upwards [sufficient,Trade.spare,Trade.base] with z b v t
  by_cases h : maximal z
  · simpa [charge,flag,h] using v (b h)
  simpa [charge,flag,h] using t

theorem fixed : Fixed charge := demand_fixed.add ((Fixed.flag maximal).scale 5)

variable (L : Limit)
theorem maximal_rate : Sample.neutral (price L.rate) ≤
    Sample.neutral (Exchange.exchangePrice L.rate) + 5*prob L maximal := by
  have v : Split older Isolated.pattern claimed := by
    filter_upwards [Isolated.usable] with z e
    exact ⟨Iff.rfl,fun d => (e d).2⟩
  rw [partition.count,v.count,event_rate,Trade.count]
  have u := Isolated.rate_le L
  unfold Sample.neutral price Isolated.price Trade.price at *
  linarith only [u]

theorem budget :
    7 + 2*L.rate positive + Sample.neutral (price L.rate) + mean L Trade.income ≤
      2*L.Q + mean L charge := by
  unfold charge
  rw [add L demand_fixed ((Fixed.flag maximal).scale 5),scale L (Fixed.flag maximal)]
  have u := maximal_rate L
  unfold prob at u
  linarith only [u,Trade.extend L]

theorem evens : 7/2 + L.rate positive + Sample.neutral (price L.rate)/2 ≤ L.Q := by
  linarith only [compare L fixed income_fixed charged,budget L]

end EvenRun
end Scene
end
end HP3D.Profile
