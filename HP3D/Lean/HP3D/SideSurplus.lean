module

public import HP3D.SideSplit

/-! When the consumed credit exceeds three it ends at a long partner. The nine-unit surplus covers its own balance and the earlier five-unit allowance. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Side
open Way Bond Revision Extension

open Assembly Relay Trade EvenRun Tier
open Run Terminal

def chargeAt (z : Scene) := Extension.cost (Extension.combined Bypass.changed) z + Bypass.extra z
def budgetAt (f : Field) (z : Scene) :=
  Extension.budget (Extension.combined Bypass.changed) (net (takeSide f) (keepSwap f)) z

theorem available_end : ∀ᶠ z in bulk, ¬erased z → ¬payable z → ¬Exchange.event z →
    remainder z = 9 → ∀ f, chargeAt z + 3 ≤ budgetAt f z := by
  filter_upwards [Bypass.changed_erased,unused,EvenRun.sufficient] with z a b c n d e m f
  have k : ¬Bypass.changed z := mt a n
  have o : ¬takeSide f z := fun u => n u.1
  have r : Bypass.extra z = 0 := by
    rw [Bypass.extra,flag_off (show ¬Transfer.event z from fun g => k (.inl g)),
      Bypass.pay_off (show ¬Bypass.event z from fun g => k (.inr g))]
    ring
  have h : flag tail z + flag EvenRun.maximal z ≤ 1 := by
    by_cases w : EvenRun.maximal z
    · rw [flag_on w,flag_off (c w).2.1]; norm_num
    rw [flag_off w,add_zero]
    exact flag_le ..
  obtain ⟨u,v⟩ := b d
  unfold chargeAt budgetAt Extension.cost Extension.budget
  rw [r,retained_budget o,no_exchange e]
  unfold Extension.claims expenses funds savedCost Endcap.saving mask gate at *
  simp only [Extension.combined,k,or_false,flag_off e] at *
  linarith only [h,u,v,m]

variable {f : Field} (h : Admissible f)
include h

omit h in
theorem budget_old : ∀ᶠ z in bulk,
    chargeAt z + 2*flag Bypass.event z + net (takeSide f) (keepSwap f) z ≤
      budgetAt f z + edges Bypass.remaining z := by
  filter_upwards [Bypass.local_bound Bypass.changed Bypass.remaining] with z a
  have d := a Iff.rfl Iff.rfl
  unfold chargeAt budgetAt Extension.budget at *
  linarith only [d]

theorem consumed_cap : ∀ᶠ z in bulk, ¬erased z → chargeAt z + adjusted f z ≤ budgetAt f z := by
  filter_upwards [budget_old (f:=f),available_end,h.2.2,erase_iff,next_previous,
    balance_at,ahead.via blocked_iff] with z a b c d t e u n
  have s : chargeAt z ≤ budgetAt f z := by
    rw [retained_budget (show ¬takeSide f z from fun w => n w.1)] at a
    have g : 0 ≤ flag Bypass.event z := by unfold flag; split <;> norm_num
    linarith only [g,a]
  have g : carry f z = 0 := ite_eq_right n
  rw [adjusted,g]
  by_cases r : 0 < f z
  · have m := c r
    have p' : erased (p z) := Classical.byContradiction fun x => n (d.mpr ⟨⟨m.due,m.live⟩,x⟩)
    rw [carry,ite_eq_left p',show next (p z) = z from t]
    rcases le_or_gt (f z) 3 with l|l
    · rw [min_eq_right l]; linarith only [s]
    have y : ¬S z := fun k => by linarith only [m.single k,l]
    have w : ¬Exchange.event z := fun k => by linarith only [m.exchanged k,l]
    have v : ¬blocked (next z) := fun k => (not_le_of_gt l) (m.consumed p' (u.mp k).1)
    have j : remainder z = 9 := by
      rw [e,ite_eq_left (And.intro m.due v),ite_eq_right m.live,ite_eq_left p',
        award,ite_eq_right y]
    rw [min_eq_left l.le]
    linarith only [b n m.intact w j f,m.cap]
  linarith only [s,r,(carry_bounds h (p z)).1]


end Side
end Scene
end
end HP3D.Profile
