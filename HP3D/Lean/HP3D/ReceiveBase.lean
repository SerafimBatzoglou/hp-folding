module

public import HP3D.RoutePrefix

/-! Route the full middle run and certify the two possible one-gap jobs which resume after any split. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Assembly
open Relay Trade Run EvenRun Transfer Extension

theorem back_up (n : ℕ) : ∀ᶠ z in bulk, above (back n z) = back n (above z) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [before.via ih,before.combine below.inverse,below.inverse.combine before]
      with z d a b
    have e : above (p z) = p (above z) := a.trans b.symm
    rw [back,show above (back n (p z)) = back n (above (p z)) from d,e,back]

theorem all_up : ∀ᶠ z in bulk, ∀ n ∈ depths,
    above (back (n-1) z) = back (n-1) (above z) := by
  apply uniform
  exact fun n _ => back_up (n-1)

theorem complete (q : Event) : ∀ᶠ z in bulk, ∀ w t, Role.pairs w t →
    routed q z w → fits q (next z) t → feasible q z := by
  filter_upwards [here,right_step,ahead_eq] with z a b d w t e u v
  obtain ⟨i,g⟩ := a
  have h := v _ (b _ g)
  simp only [next,Move.go,jobs,d.1] at h
  exact ⟨i,g.2,w,u i g,t,e,h⟩

theorem resume (q : Event) : ∀ᶠ z in bulk, acts q z .off →
    (Exchange.Single z → fits q z .resumeSingle) ∧ (D z → fits q z .resumeLong) := by
  filter_upwards [interior] with z g d
  constructor
  · intro u
    apply inspect g (by decide) d _ (by simp [Role.extension])
    have t : tag z (addr z) = .single := blue u
    simp [Role.prior,decideRole,t]
  intro u
  apply inspect g (by decide) d _ (by simp [Role.extension])
  have t : tag z (addr z) = .demand := red u
  simp [Role.prior,decideRole,t]

variable {q : Event} (v : Suitable q)
include v

theorem middle : ∀ᶠ z in bulk, ∀ n, Pattern n z → routed q (low z) .finish := by
  filter_upwards [below.via (feed v),below.via all_up,below.undo,below.via late_iff,
    below.via (continue_at q),below.via (finish v)]
    with z a b c l d e n h
  have o : ¬D (above (back (n-1) (low z))) := by
    rw [show above (back (n-1) (low z)) = back (n-1) (above (low z)) from b n h.bound,
      show above (low z) = z from c]
    exact h.above
  have u := a n h.bound h.middle (fun i g => h.far (i+1) (by omega)) o
  have f : transit (low z) :=
    ⟨l.mpr (prefix_pair h.bound h.middle),h.far 0 (by omega),
      h.far 1 (by have m := (range_depth h.bound).1; omega)⟩
  exact d u _ (.inr (.inl rfl)) (e f ⟨h.single,h.beyond,h.last⟩)

end Assembly
end Scene
end
end HP3D.Profile
