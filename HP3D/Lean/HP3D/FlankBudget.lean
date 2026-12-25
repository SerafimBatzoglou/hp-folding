module

public import HP3D.SideDiagonal

/-! Preserve the five edge payments through a simultaneous relocation of tips. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Side
open Way Bond Revision Extension

variable (p j : Event) (k : Bond) (L : Limit)

theorem adequate (v : sound j) : mean L (Bond.survive p k) ≤ mean L (kept p j k) := by
  apply compare L (fixed_survive p k) (kept_fixed p j k)
  have t : ∀ᶠ z in bulk, 0 < k.due z → ¬p z → ¬p (k.step.go z) →
      k.due z ≤ kept p j k z := by
    cases k with
    | direct => exact vertical p j v
    | oblique => exact diagonal p j v
    | opposite w => exact across p j w
  filter_upwards [t] with z h
  have a : 0 ≤ kept p j k z := Fund.money_nonneg ..
  unfold Bond.survive gate
  split
  next e =>
    by_cases d : 0 < k.due z
    · exact h d e.1 e.2
    exact (le_of_not_gt d).trans a
  exact a

theorem share_total : mean L (share p j) = total L (kept p j) := by
  have a := kept_fixed p j direct
  have b := kept_fixed p j oblique
  have c := kept_fixed p j (.opposite flat)
  have d := kept_fixed p j (.opposite tilt)
  have e := kept_fixed p j (.opposite high)
  rw [congr L (share_fixed p j) (((a.add b).scale 2).add ((c.add d).add e)) (by
    filter_upwards [below_eq,slant_eq,other_eq flat,other_eq tilt,other_eq high] with z f g h i j
    simp only [share,Fund.share,kept,step,Move.go,f,g,h,i,j])]
  rw [add L ((a.add b).scale 2) ((c.add d).add e),scale L (a.add b),add L a b,
    add L (c.add d) e,add L c d]
  rfl

theorem pay (v : sound j) : total L (Bond.survive p) ≤ mean L (share p j) := by
  rw [share_total]
  unfold total
  linarith only [adequate p j direct L v,adequate p j oblique L v,adequate p j (.opposite flat) L v,
    adequate p j (.opposite tilt) L v,adequate p j (.opposite high) L v]

variable {q : Event}

theorem bound (h : certified p j q) (v : sound j) :
    7 + 2*L.rate positive + Sample.neutral (EvenRun.price L.rate) + mean L (Extension.budget p (net j q)) ≤
      2*L.Q + mean L (Extension.cost p) := by
  unfold Extension.budget Extension.cost
  rw [add L (remainder_fixed.add (Revision.cost_fixed p)) (net_fixed j q),
    add L remainder_fixed (Revision.cost_fixed p),
    add L claims_fixed ((Bond.fixed_gate p Bond.load_fixed).scale 2),
    scale L (Bond.fixed_gate p Bond.load_fixed)]
  linarith only [L.side h,Bond.allowance L,pay p j L v,Bond.restore_loss L p,Extension.price L]

theorem score {f : Field} (h : certified p j q) (v : sound j) (u : Fixed f)
    (a : ∀ᶠ z in bulk, Extension.cost p z + f z ≤ Extension.budget p (net j q) z) :
    7/2 + L.rate positive + Sample.neutral (EvenRun.price L.rate)/2 + mean L f/2 ≤ L.Q := by
  have d := compare L ((Extension.cost_fixed p).add u) (budget_fixed p (net_fixed j q)) a
  rw [add L (Extension.cost_fixed p) u] at d
  linarith only [d,bound p j L h v]


end Side
end Scene
end
end HP3D.Profile
