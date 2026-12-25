module

public import HP3D.SideRequest

/-! An activated side at a pair start may be due to its partner alone. In that case the partner blocks every competing change at the start. -/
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

variable {f : Field} (h : Admissible f)
include h

theorem partner : ∀ᶠ z in bulk, erased z → 0 < f (next z) →
    blocked (next z) ∧ slots z ∧ ¬S z ∧ ¬Exchange.event z ∧ ¬Bypass.changed z ∧
    ¬payable z ∧ secure z := by
  filter_upwards [ahead.via h.2.2,previous_next,ahead.via blocked_iff,long_partner,
    Exchange.flags,bypass_flags,Transfer.allowed,payment_flags,
    below.inverse.via erased_miss] with z a e b g x y d v t r u
  have m := a u
  have p := m.previous
  rw [show EvenRun.p (next z) = z from e] at p
  have s := g (b.mp m.due).1
  exact ⟨m.due,p r,s,fun k => (x k).2.2.2.1 m.due,
    fun k => k.elim (fun w => s (d w).1.2.2.1) (fun w => (y w).2 m.due),
    fun k => (v k).2.1 m.due,fun w => (p r).1 (Run.reserve (t w)),
    fun w => (s (F₁_iff.mp w).2).elim⟩

theorem permitted : ∀ᶠ z in bulk, takeSide f z →
    candidateAt (keepSwap f) z ∧ secure z := by
  filter_upwards [h.2.2,partner h] with z a b t
  have n : ¬keepSwap f z := fun w => w.2 t
  rcases t.2.1 with c|c
  · have m := a c
    exact ⟨⟨⟨t.1,m.intact,n⟩,fun k => k.elim m.draw t.2.2,m.tests⟩,m.safe⟩
  obtain ⟨_,u,_,_,y,d,s⟩ := b t.1 c
  exact ⟨⟨⟨t.1,d,n⟩,y,u⟩,s⟩

theorem selected_sound : sound (takeSide f) := by
  filter_upwards [permitted h] with z a b
  exact (a b).2


end Side
end Scene
end
end HP3D.Profile
