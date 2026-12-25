module

public import HP3D.IsolatedPair

/-! Exclude both older length discounts at the endpoint of the isolated pair. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Isolated
open Run Terminal Trade

theorem not_tail : ∀ᶠ z in bulk, rare z → ¬tail z := by
  filter_upwards [before.via duet_iff,before.via first_iff,next_previous] with z a f e t h
  have m := a.mp h
  unfold next Trade.prev at e
  rw [e] at m
  exact t ⟨(f.mp m.1.1).2,m.1.2.2,m.2⟩

theorem earlier_blocked : ∀ᶠ z in bulk, claimed z →
    D (Trade.prev (Trade.prev z)) ∧ M (low (Trade.prev (Trade.prev z))) := by
  filter_upwards [before.via (before.via three_iff),before.via (before.via (before.via four_iff)),
    before.via (before.via (before.via four_targets)),
    before.via (before.via next_previous)] with z t f b e h
  rcases h with h|h
  · have a := (t.mp h.1).1
    exact ⟨(F_info a).1,reserve (F_info ((signal_and ..).mp h.2.1).1).1⟩
  have i := (f.mp h.1).2.1
  have j := (b.mp h.2).2.1
  rw [show next (before.go (before.go (before.go z))) = before.go (before.go z) from e] at i j
  exact ⟨i,j⟩

theorem usable : ∀ᶠ z in bulk, pattern z → Trade.surplus z ∧ ¬claimed z := by
  filter_upwards [consumed,blocked_iff,ahead.via blocked_iff,pair,not_payable,
    not_tail,earlier_blocked] with z e g b u t a w p
  have ⟨_,d,l,r,k⟩ := p
  have s := g.mpr ⟨d,positiveM r.1⟩
  have n : ¬blocked (next z) := fun y => r.2.2 (b.mp y).1 (b.mp y).2
  exact ⟨e s n (u p) (t r) (a k),fun h => l.2.1 (w h).1 (w h).2⟩

theorem combining (L : Limit) :
    7/2 + L.rate positive + Sample.neutral (Trade.price L.rate)/2 +
      5*prob L pattern/2 ≤ L.Q := by
  let p : Event := fun z => pattern z ∨ claimed z
  have d : Split p pattern claimed := by
    filter_upwards [usable] with z u
    exact ⟨Iff.rfl,fun h => (u h).2⟩
  have y := Trade.pay L p (by
    filter_upwards [usable,enough] with z u v h
    exact h.elim (fun a => (u a).1) v)
  rw [d.count,Trade.count] at y
  unfold Sample.neutral Trade.price at *
  linarith only [y]

end Isolated
end Scene
end
end HP3D.Profile
