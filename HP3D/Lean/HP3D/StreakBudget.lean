module

public import HP3D.ExchangePrice

/-! At a consumed terminal miss the spare five ordered units can coexist with the EXCHANGE credit. Charge each endpoint only once. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Trade
open Run Terminal

def surplus (z : Scene) := ¬payable z ∧ ¬tail z ∧ ¬erased z ∧ remainder z = award z
def tapped := done Exchange.event
def demand (z : Scene) := expenses z + 4*flag Exchange.event z
def income (z : Scene) := funds z + 4*flag tapped z

theorem base : ∀ᶠ z in bulk, demand z ≤ income z :=
  Terminal.allowance Exchange.event Exchange.ready Exchange.unused_event

theorem spare : ∀ᶠ z in bulk, surplus z → demand z + 5 ≤ income z := by
  filter_upwards [unused,Exchange.flags] with z b f h
  obtain ⟨n,t,a,q⟩ := h
  have g : ¬tapped z := fun w => a w.2.1
  simp only [demand,income,(b n).2,(b n).1,flag,ite_eq_right g,ite_eq_right t,q,award]
  by_cases v : Exchange.event z
  · rw [ite_eq_left v,ite_eq_right (f v).2.1]; norm_num
  rw [ite_eq_right v]
  split <;> norm_num

theorem consumed : ∀ᶠ z in bulk, blocked z → ¬blocked (ahead.go z) →
    erased (before.go z) → ¬payable z → ¬tail z → surplus z := by
  filter_upwards [balance_at,erase_iff,interior,before_eq] with z b d e p m n f v q
  have u : ¬canceled z := by
    intro k
    simp only [erased,Move.go,p.1,p.2] at f
    exact (Release.at_head z.fits (index_ok e).1 k).2 f
  exact ⟨v,q,fun g => (d.mp g).2 f,by
    rw [b,ite_eq_left (And.intro m n),ite_eq_right u,ite_eq_left f]⟩

theorem at_safe : ∀ᶠ z in bulk, D z → ¬D (ahead.go z) → Y (below.go z) →
    erased (before.go z) → ¬F (before.go z) → surplus z := by
  filter_upwards [blocked_iff,ahead.via blocked_iff,consumed,safe_ineligible,before.via duet_iff]
    with z b v u s a d n g f t
  exact u (b.mpr ⟨d,(wall_iff.mp (safe_wall g)).1⟩) (fun h => n (v.mp h).1)
    f (s g) (fun h => t (a.mp h).1.1)

theorem demand_fixed : Fixed demand := expenses_fixed.add ((Fixed.flag Exchange.event).scale 4)
theorem income_fixed : Fixed income := funds_fixed.add ((Fixed.flag tapped).scale 4)

theorem extend (L : Limit) :
    7 + 2*L.rate positive + Sample.neutral (Exchange.exchangePrice L.rate) + mean L income ≤
      2*L.Q + mean L demand := by
  have u := (Fixed.flag tapped).scale 4
  have v := enhanced L (counted Exchange.event) u
  change _ + mean L (fun z => 4*flag tapped z) ≤ _ at v
  have r : Sample.neutral (Exchange.exchangePrice L.rate) =
      Sample.neutral (zeroPrice L.rate) + 4*prob L Exchange.event := by
    rw [Exchange.event_rate]; unfold Sample.neutral Exchange.exchangePrice; ring
  unfold income demand
  rw [add L funds_fixed u,add L expenses_fixed ((Fixed.flag Exchange.event).scale 4),
    scale L (Fixed.flag Exchange.event),r]
  unfold prob
  linarith only [v]

theorem pay (L : Limit) (p : Event) (h : ∀ᶠ z in bulk, p z → surplus z) :
    7/2 + L.rate positive + Sample.neutral (Exchange.exchangePrice L.rate)/2 +
      5*prob L p/2 ≤ L.Q := by
  have m := compare L (demand_fixed.add ((Fixed.flag p).scale 5)) income_fixed (by
    filter_upwards [h,base,spare] with z u t v
    by_cases g : p z
    · simpa [flag,g] using v (u g)
    simpa [flag,g] using t)
  rw [add L demand_fixed ((Fixed.flag p).scale 5),scale L (Fixed.flag p)] at m
  unfold prob
  linarith only [m,extend L]

end Trade
end Scene
end
end HP3D.Profile
