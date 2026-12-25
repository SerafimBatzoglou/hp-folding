module

public import HP3D.ReceiveBase

/-! Discharge the physical scheduling condition for all CASCADE products and keep the entire earlier exchange total. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Assembly
open Relay Trade Run EvenRun Transfer Extension

theorem draw (q : Event) : ∀ᶠ z in bulk, acts q z (.two .save) → D (low z) →
    routed q (low z) .finish → routed q z .draw := by
  filter_upwards [interior,marks,below.via here,at_low] with z g m a b e d c i h
  obtain ⟨j,u⟩ := a
  have t : fits q z .draw := by
    apply inspect g (by decide) e _ (by simp [Role.extension])
    simp [Role.prior,decideRole,m.2.1,red d]
  exact (c j u).draw (t i h) (b _ h _ u)

theorem transfer {q : Event} (v : Suitable q) :
    ∀ᶠ z in bulk, Transfer.event z → feasible q z := by
  filter_upwards [Transfer.decode,Transfer.allowed,Exchange.flags,pair v,middle v,draw q,
    complete q,ahead.via (resume q),single_after] with z a b c d e f g u w h
  obtain ⟨l,r⟩ := b h
  have t : ¬q z := fun j => (c (v z j).1).2.1 l.2.2.1
  obtain ⟨x,y⟩ := d ⟨r,l.1.1,t⟩
  rw [ite_eq_left l.2.2.1] at x
  obtain ⟨n,m,p⟩ := h
  have o := a n m p
  exact g .draw .resumeSingle (.inl ⟨.inl rfl,rfl⟩)
    (f x (prefix_pair m o.middle).1 (e n o)) ((u y).1 (w.mp o.partner))

theorem cascade (L : Limit) :
    7/2 + L.rate positive + Sample.neutral (Transfer.price L.rate)/2 ≤ L.Q := by
  have g : Suitable tapped := fun _ d => d
  refine Transfer.promised L _ _ (assemble Transfer.event g.feasible) (fun _ d => d.2.1)
    g.feasible ?_ (Eventually.of_forall fun _ => Iff.rfl)
  filter_upwards [transfer g,Transfer.allowed] with z a b
  exact ⟨fun d => d.1,fun d => ⟨d,(b d).2,a d⟩⟩

end Assembly
end Scene
end
end HP3D.Profile
