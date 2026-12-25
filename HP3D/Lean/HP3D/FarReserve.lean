module

public import HP3D.FarTest

/-! The two possible issuers above a protected ray are both excluded by the far test. -/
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

theorem aligned (w : Role) (t : Tier) (d : ((0,1),t) ∈ w.extension) : w.first := by
  revert d; cases w <;> cases t <;> unfold Role.first <;> decide

theorem behind (w : Role) (t : Tier) (d : ((1,1),t) ∈ w.extension) :
    w = .finish ∨ w = .slideLong := by
  revert d; cases w <;> cases t <;> decide

theorem exposed {z : Scene} (d : ¬M z ∨ T z) : ¬D z := by
  rcases d with d|d
  · exact mt Run.reserve d
  have h : Exchange.Single z := by
    rw [T,read_test,fresh,Bool.and_eq_true] at d
    rw [Exchange.Single,read_test]
    exact d.1
  exact (Exchange.single_info h).2.1

variable (q : Event)

theorem preceding (v : Suitable q) : ∀ᶠ z in bulk, clear z → ∀ i, At (p z) i →
    roles q (p z) (p z).i.1 i ≠ .finish ∧ roles q (p z) (p z).i.1 i ≠ .slideLong := by
  filter_upwards [before.via (finish_test q),before.via (slide_test q v),no_double,
    next_previous] with z a b c d h i e
  constructor
  · intro w
    exact c h (a i e w).1 (a i e w).2
  intro w
  have t := b i e w
  rw [show next (p z) = z from d] at t
  exact small h t

theorem no_reserve (v : Suitable q) : ∀ᶠ z in bulk, clear z → ¬D (low z) →
    ∀ l j, color z.i.1 = color l → ∀ t, t ≠ center →
      ¬Relay.reserve (roles q z) z.s l j (addr (low z),t) := by
  filter_upwards [here,before.via here,low_addr,before.via right_addr,next_previous,
    preceding q v,first_test q] with z a b e f r g u h n l j c t m d
  have k := ((authority q z).extra d).2
  rw [← c] at k
  change issuer (tag z) (addr (low z),t) = pathAt z.s l j at k
  have x : tag z (addr (low z)) = marked (low z) := by
    unfold marked tag
    change ink z.s z.a z.r _ _ = ink z.s z.a z.r _ _
    rw [e.1]
  simp only [issuer,m,ite_false,x,Assembly.read (low z),ite_eq_right n] at k
  rw [e.2] at k
  obtain ⟨⟨w,o⟩,y,p₁⟩ := d
  obtain ⟨p₂,rfl⟩ := Prod.mk.inj p₁
  change pathAt z.s l j + w = addr (low z) at p₂
  rw [e.2] at p₂
  by_cases s : Exchange.Single (low z)
  · simp only [ite_eq_left s,add_sub_cancel_right] at k
    obtain ⟨i,a⟩ := a
    obtain ⟨rfl,rfl⟩ := Swap.inject c (a.place.trans k)
    rw [a.place] at p₂
    obtain rfl := add_left_cancel p₂
    exact small h (u i a (aligned _ _ y))
  simp only [ite_eq_right s] at k
  obtain ⟨i,b⟩ := b
  change (next (p z)).i.1 = (p z).i.1 ∧ addr (next (p z)) = addr (p z)+(1,0) at f
  rw [show next (p z) = z from r] at f
  have l₁ : addr z+(0,1) = addr (p z)+(1,1) := by
    rw [f.2,add_assoc,show ((1,0):Pos)+(0,1) = (1,1) by decide]
  rw [l₁,add_sub_cancel_right] at k
  obtain ⟨rfl,rfl⟩ := Swap.inject ((congrArg color f.1.symm).trans c) (b.place.trans k)
  rw [l₁,← k] at p₂
  obtain rfl := add_left_cancel p₂
  exact (behind _ _ y).elim (g h i b).1 (g h i b).2


end Side
end Scene
end
end HP3D.Profile
