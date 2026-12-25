module

public import HP3D.BonusLimit

/-! A swap event pays four, using its actual two edges or the spare end balance if no exchange is needed. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Terminal
open Run

def feasible (z : Scene) := Swap.Ready z.fits z.i
def done (p : Event) (z : Scene) := p z ∧ erased z ∧ feasible z

theorem counted (p : Event) : Extra restored (fun z => 4*flag (done p) z) := by
  intro s a r h
  let I := s.grid.filter (fun i => done p ⟨s,a,r,h,i⟩)
  refine ⟨4*I.card,?_,Swap.reward h (fun i g => (mem_filter.mp g).2.2.2)⟩
  simp only [I,flag,card_filter,Nat.cast_mul,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Nat.cast_ofNat,mul_sum]
  exact le_rfl

theorem allowance (p : Event)
    (e : ∀ᶠ z in bulk, p z → erased z → feasible z)
    (v : ∀ᶠ z in bulk, p z → ¬erased z → ¬payable z ∧ remainder z = 9) :
    ∀ᶠ z in bulk, expenses z + 4*flag p z ≤ funds z + 4*flag (done p) z := by
  filter_upwards [basic,unused,e,v] with z b g t u
  by_cases m : p z
  · by_cases h : erased z
    · have k : done p z := ⟨m,h,t m h⟩
      simp [flag,k,m,b]
    obtain ⟨q,w⟩ := u m h
    rw [(g q).2,(g q).1,w]
    linarith only [flag_le tail z,flag_le p z,flag_ge (done p) z]
  simp [flag,m,done,b]

theorem enhanced (L : Limit) {b : Field} (h : Extra restored b) (t : Fixed b) :
    7 + 2*L.rate positive + Sample.neutral (zeroPrice L.rate) + mean L funds + mean L b ≤
      2*L.Q + mean L expenses := by
  linarith only [L.extra h t, Bond.allowance L, Revision.pay restored L,
    Bond.restore_loss L restored, expenses_eq L,funds_eq L]

theorem swaps (L : Limit) (p : Event)
    (e : ∀ᶠ z in bulk, p z → erased z → feasible z)
    (v : ∀ᶠ z in bulk, p z → ¬erased z → ¬payable z ∧ remainder z = 9) :
    7/2 + L.rate positive + Sample.neutral (zeroPrice L.rate)/2 + 2*prob L p ≤ L.Q := by
  have t := (Fixed.flag (done p)).scale 4
  have m := compare L (expenses_fixed.add ((Fixed.flag p).scale 4)) (funds_fixed.add t)
    (allowance p e v)
  rw [add L expenses_fixed ((Fixed.flag p).scale 4),add L funds_fixed t,scale L (Fixed.flag p)] at m
  unfold prob
  linarith only [m,enhanced L (counted p) t]

end Terminal
end Scene
end
end HP3D.Profile
