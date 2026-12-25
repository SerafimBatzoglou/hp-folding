module

public import HP3D.RunTradeEnd

/-! The exact two additional products for maximal three- and four-request runs. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Trade
open Run Terminal

theorem split : Split claimed endThree endFour := by
  filter_upwards [before.via (before.via three_iff),before.via (before.via first_iff),
    before.via (before.via (before.via four_iff))] with z a b c
  refine ⟨Iff.rfl,fun g f => ?_⟩
  exact (b.mp (a.mp g.1).1).2 (F_info (c.mp f.1).1).1

def rates (r : Rates) (i : Bool) :=
  tripleCost three starting emptyTwo r i + pairCost four fourM r i

variable (L : Limit)
theorem twice (p : Event) : prob L (fun z => p (prev (prev z))) = prob L p :=
  (before.prob_shift L (fun z => p (prev z))).trans (before.prob_shift L p)

theorem count : prob L claimed = Sample.neutral (rates L.rate) := by
  have a : prob L endThree = Sample.neutral (tripleCost three starting emptyTwo L.rate) :=
    (twice L trio).trans (vertical_three L _ _ _)
  have b : prob L endFour = Sample.neutral (pairCost four fourM L.rate) :=
    (twice L (fun z => quartet (prev z))).trans
      ((before.prob_shift L quartet).trans (pair_prob L 0 _ _))
  rw [split.count,a,b]
  unfold Sample.neutral rates
  ring

def price (r : Rates) (i : Bool) := Exchange.exchangePrice r i + 5*rates r i

theorem runtrade : 7/2 + L.rate positive + Sample.neutral (price L.rate)/2 ≤ L.Q := by
  have t := pay L claimed enough
  rw [count] at t
  unfold Sample.neutral price at *
  linarith only [t]

end Trade
end Scene
end
end HP3D.Profile
