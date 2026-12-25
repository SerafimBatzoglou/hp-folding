module

public import HP3D.RelayEarns

/-! A common inequality for all later changes, relative to the verified price through even streaks. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Extension
open Terminal

def claims (z : Scene) := billTotal z + 4*flag Exchange.event z + 5*flag EvenRun.maximal z
def cost (p : Event) (z : Scene) := claims z + 2*Bond.gate p Bond.load z
def budget (p : Event) (b : Field) (z : Scene) :=
  remainder z + Revision.savedCost p z + b z

theorem bill_fixed : Fixed billTotal :=
  ((((Fixed.flag short).scale 5).add ((Fixed.flag Terminal.long).scale 9)).add
    ((Fixed.flag lastZero).scale 9)).add ((Fixed.flag tail).scale 5)

theorem claims_fixed : Fixed claims :=
  (bill_fixed.add ((Fixed.flag Exchange.event).scale 4)).add ((Fixed.flag EvenRun.maximal).scale 5)

variable (p : Event) {b : Field} (L : Limit)

theorem cost_fixed : Fixed (cost p) :=
  claims_fixed.add ((Bond.fixed_gate p Bond.load_fixed).scale 2)
theorem budget_fixed (v : Fixed b) : Fixed (budget p b) :=
  (remainder_fixed.add (Revision.cost_fixed p)).add v

theorem old (z : Scene) : cost restored z ≤ EvenRun.charge z := by
  unfold cost claims EvenRun.charge Trade.demand expenses
  linarith only

theorem price : Sample.neutral (EvenRun.price L.rate) ≤
    Sample.neutral (Run.forcedPrice L.rate) + mean L claims := by
  have t := EvenRun.maximal_rate L
  have a := expenses_eq L
  unfold expenses at a
  rw [add L bill_fixed ((Bond.fixed_gate restored Bond.load_fixed).scale 2),
    scale L (Bond.fixed_gate restored Bond.load_fixed)] at a
  have e : Sample.neutral (Exchange.exchangePrice L.rate) =
      Sample.neutral (zeroPrice L.rate) + 4*prob L Exchange.event := by
    rw [Exchange.event_rate]
    unfold Sample.neutral Exchange.exchangePrice
    ring
  unfold claims
  rw [add L (bill_fixed.add ((Fixed.flag Exchange.event).scale 4))
      ((Fixed.flag EvenRun.maximal).scale 5),
    add L bill_fixed ((Fixed.flag Exchange.event).scale 4),scale L (Fixed.flag Exchange.event),
    scale L (Fixed.flag EvenRun.maximal)]
  unfold prob at e t
  linarith only [a,e,t]

theorem bound (h : Extra p b) (v : Fixed b) :
    7 + 2*L.rate positive + Sample.neutral (EvenRun.price L.rate) + mean L (budget p b) ≤
      2*L.Q + mean L (cost p) := by
  unfold budget cost
  rw [add L (remainder_fixed.add (Revision.cost_fixed p)) v,
    add L remainder_fixed (Revision.cost_fixed p),
    add L claims_fixed ((Bond.fixed_gate p Bond.load_fixed).scale 2),
    scale L (Bond.fixed_gate p Bond.load_fixed)]
  linarith only [L.extra h v,Bond.allowance L,Revision.pay p L,Bond.restore_loss L p,price L]

theorem score {f : Field} (h : Extra p b) (v : Fixed b) (u : Fixed f)
    (a : ∀ᶠ z in bulk, cost p z + f z ≤ budget p b z) :
    7/2 + L.rate positive + Sample.neutral (EvenRun.price L.rate)/2 + mean L f/2 ≤ L.Q := by
  have d := compare L ((cost_fixed p).add u) (budget_fixed p v) a
  rw [add L (cost_fixed p) u] at d
  linarith only [d,bound p L h v]

end Extension
end Scene
end
end HP3D.Profile
