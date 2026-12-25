module

public import HP3D.UpgradeSchedule

/-! On the upstream row and the level opposite row, only one of the two possible neighbors can be deleted. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

open Way
namespace Bond

theorem spaced : ∀ᶠ z in bulk, erased z → ¬erased (ahead.go z) := by
  filter_upwards [ahead.via erase_iff,ahead.undo] with z a e h v
  have w := (a.mp v).2
  rw [show before.go (ahead.go z) = z from e] at w
  exact w h

theorem behind : ∀ᶠ z in bulk,
    ahead.go (below.inverse.go z) = slant.inverse.go z :=
  (below.inverse.combine ahead).mono fun _ e => e

theorem sideways : ∀ᶠ z in bulk,
    ahead.go ((other flat).go z) = (other tilt).go z :=
  ((other flat).combine ahead).mono fun _ e => e

theorem up_exclusive : ∀ᶠ z in bulk, 0 < direct.incoming z → ¬0 < oblique.incoming z := by
  filter_upwards [below.inverse.via spaced,behind,direct.incoming_ends,oblique.incoming_ends]
    with z p e a b u v
  rw [e] at p
  exact p (a u).2 (b v).2

theorem side_exclusive : ∀ᶠ z in bulk, 0 < (opposite flat).due z → ¬0 < (opposite tilt).due z := by
  filter_upwards [(other flat).via spaced,sideways,(opposite flat).endpoints,(opposite tilt).endpoints]
    with z p e a b u v
  rw [e] at p
  exact p (a u).2 (b v).2

def fromAbove (z : Scene) := direct.incoming z + oblique.incoming z
def fromSide (z : Scene) := (opposite flat).due z + (opposite tilt).due z

theorem up_bound : ∀ᶠ z in bulk, fromAbove z ≤ 2 ∧ (¬F z → fromAbove z ≤ 1) := by
  filter_upwards [up_exclusive,below.inverse.via upper_two,
    slant.inverse.via (oblique.upper_one (by decide)),direct.incoming_start]
    with z e a b t
  change direct.incoming z ≤ 2 at a
  change oblique.incoming z ≤ 1 at b
  unfold fromAbove
  by_cases g : 0 < direct.incoming z
  · have w := le_of_not_gt (e g)
    exact ⟨by linarith only [w,a],fun n => by linarith only [w,t n]⟩
  have w := le_of_not_gt g
  exact ⟨by linarith only [w,b],fun _ => by linarith only [w,b]⟩

theorem side_bound : ∀ᶠ z in bulk, fromSide z ≤ 1 := by
  filter_upwards [side_exclusive,(opposite flat).upper_one (by decide),
    (opposite tilt).upper_one (by decide)] with z e a b
  unfold fromSide
  by_cases g : 0 < (opposite flat).due z
  · linarith only [a,le_of_not_gt (e g)]
  linarith only [b,le_of_not_gt g]

theorem no_forward : ∀ᶠ z in bulk,
    ¬erased (below.go z) → ¬erased (slant.go z) →
    load z ≤ fromAbove z + fromSide z + (opposite high).due z := by
  filter_upwards [direct.endpoints,oblique.endpoints] with z a b u v
  have x : direct.due z ≤ 0 := le_of_not_gt fun t => u (a t).2
  have y : oblique.due z ≤ 0 := le_of_not_gt fun t => v (b t).2
  unfold load fromAbove fromSide
  linarith only [x,y]

theorem transfer_bound : ∀ᶠ z in bulk,
    ¬erased (below.go z) → ¬erased (slant.go z) → load z ≤ 4 := by
  filter_upwards [no_forward,up_bound,side_bound,(opposite high).upper_one (by decide)]
    with z g a b t u v
  linarith only [g u v,a.1,b,t]

end Bond
end Scene
end
end HP3D.Profile
