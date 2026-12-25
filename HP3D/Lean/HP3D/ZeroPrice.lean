module

public import HP3D.TwoSafe

/-! An extensible local budget. The two-safe tail costs five, leaving four for a possible long exchange. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Terminal
open Run

def billTotal (z : Scene) := allocation z + 5*flag tail z
def funds (z : Scene) := remainder z + Revision.savedCost restored z
def expenses (z : Scene) := billTotal z + 2*Bond.gate restored Bond.load z

theorem unused : ∀ᶠ z in bulk, ¬payable z →
    funds z = remainder z ∧ expenses z = 5*flag tail z := by
  filter_upwards [returned,bill] with z e b h
  have u : ¬restored z := fun g => h (e.mp g).2
  have k : Revision.savedCost restored z = 0 :=
    ite_eq_right (show ¬Revision.mask restored z z.i from u)
  simp [expenses,billTotal,funds,k,b,Bond.gate,u,h]

theorem basic : ∀ᶠ z in bulk, expenses z ≤ funds z := by
  filter_upwards [tail_fund,unused,unspent] with z v e u
  by_cases h : tail z
  · obtain ⟨n,_,p⟩ := v h
    rw [(e n).2,(e n).1,p,award,flag,ite_eq_left h]
    split <;> norm_num
  simpa [expenses,billTotal,funds,flag,h] using u

theorem expenses_fixed : Fixed expenses :=
  (((((Fixed.flag short).scale 5).add ((Fixed.flag long).scale 9)).add
    ((Fixed.flag lastZero).scale 9)).add ((Fixed.flag tail).scale 5)).add
    ((Bond.fixed_gate restored Bond.load_fixed).scale 2)
theorem funds_fixed : Fixed funds := remainder_fixed.add (Revision.cost_fixed restored)

def zeroPrice (r : Rates) (i : Bool) := endPrice r i +
  9*tripleCost doubleD finalSlot empty r i + 5*pairCost exactlyTwo bothSafe r i

variable (L : Limit)
theorem slot_rate : prob L lastZero = Sample.neutral (tripleCost doubleD finalSlot empty L.rate) := by
  rw [← triple_prob L 0 (-1)]
  apply prob_iff
  filter_upwards [after_below,slant.combine below] with z a b
  rw [lastZero,a,b]
  rfl

theorem price_eq : Sample.neutral (zeroPrice L.rate) = Sample.neutral (forcedPrice L.rate) +
    5*prob L short + 9*prob L long + 9*prob L lastZero + 5*prob L tail := by
  have d : prob L tail = Sample.neutral (pairCost exactlyTwo bothSafe L.rate) :=
    (before.prob_shift L duet).trans (pair_prob L 0 _ _)
  rw [slot_rate,d,← total]
  unfold Sample.neutral zeroPrice
  ring

theorem expenses_eq :
    Sample.neutral (forcedPrice L.rate) + mean L expenses =
      Sample.neutral (zeroPrice L.rate) + 2*mean L (Bond.gate restored Bond.load) := by
  have a := (Fixed.flag short).scale 5
  have b := (Fixed.flag long).scale 9
  have c := Bond.fixed_gate restored Bond.load_fixed
  have f := (Fixed.flag lastZero).scale 9
  have d := (Fixed.flag tail).scale 5
  unfold expenses billTotal allocation extra
  rw [price_eq,add L (((a.add b).add f).add d) (c.scale 2),
    add L ((a.add b).add f) d,add L (a.add b) f,add L a b,scale L (Fixed.flag short),
    scale L (Fixed.flag long),scale L (Fixed.flag lastZero),scale L (Fixed.flag tail),scale L c]
  unfold prob
  ring

theorem funds_eq : mean L funds = mean L remainder + mean L (Revision.savedCost restored) :=
  add L remainder_fixed (Revision.cost_fixed _)

theorem final_zero : 7/2 + L.rate positive + Sample.neutral (zeroPrice L.rate)/2 ≤ L.Q := by
  linarith only [compare L expenses_fixed funds_fixed basic,expenses_eq L,funds_eq L,
    Revision.consequence restored L valid]

end Terminal
end Scene
end
end HP3D.Profile
