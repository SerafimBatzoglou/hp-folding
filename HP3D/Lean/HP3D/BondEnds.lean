module

public import HP3D.BondCaps

/-! A positive charge joins two deletions. Cross-face charges have the same value from either end. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

open Way
namespace Bond

theorem lost_iff : ∀ᶠ z in bulk, z.i ∈ Release.losses z.fits ↔ erased z := by
  filter_upwards [interior] with z d
  simp only [Release.losses,mem_filter,grid_mem.mpr (index_ok d),Release.removed,
    (inner_ok d).1,not_true_eq_false,false_or,true_and,erased]

theorem endpoints (k : Bond) : ∀ᶠ z in bulk,
    0 < k.due z → erased z ∧ erased (k.step.go z) := by
  filter_upwards [k.covered,lost_iff,k.step.via lost_iff] with z e x y v
  have p := v.trans_le e
  unfold fare Fund.money at p
  split at p
  next b => exact ⟨x.mp b.1,y.mp b.2⟩
  exact False.elim (lt_irrefl _ p)

theorem reverse_other (w : Way) :
    ∀ᶠ z in bulk, (other w).go ((other w).go z) = z :=
  (other w).undo

theorem fare_swap (w : Way) :
    ∀ᶠ z in bulk, fare (other w) ((other w).go z) = fare (other w) z := by
  filter_upwards [reverse_other w] with z h
  rw [fare,h]
  exact Fund.money_swap _ _ (z.i,((other w).go z).i)

theorem cross_swap (w : Way) :
    ∀ᶠ z in bulk, due (opposite w) ((other w).go z) = due (opposite w) z := by
  filter_upwards [reverse_other w,fare_swap w] with z h u
  have v : Run.across w ((other w).go z) ↔ Run.across w z := by
    simp only [Run.across,Run.bothLost,h]
    tauto
  simp only [due,initial,step,h,u,flag,eligible,v,and_comm]
  rfl

def incoming (k : Bond) (z : Scene) := k.due (k.step.inverse.go z)

theorem incoming_fixed (k : Bond) : Fixed k.incoming := k.step.inverse.fixed k.fixed

theorem incoming_ends (k : Bond) : ∀ᶠ z in bulk, 0 < k.incoming z →
    erased z ∧ erased (k.step.inverse.go z) := by
  filter_upwards [k.step.inverse.via k.endpoints,k.step.inverse.undo] with z e u h
  rw [Move.inv_inv] at u
  obtain ⟨a,b⟩ := e h
  exact ⟨u ▸ b,a⟩

def load (z : Scene) := direct.due z + oblique.due z + direct.incoming z +
  oblique.incoming z + (opposite flat).due z + (opposite tilt).due z + (opposite high).due z

theorem load_fixed : Fixed load :=
  ((((((direct.fixed.add oblique.fixed).add direct.incoming_fixed).add oblique.incoming_fixed).add
    (opposite flat).fixed).add (opposite tilt).fixed).add (opposite high).fixed)

theorem load_pos (z : Scene) : 0 ≤ load z := by
  unfold load incoming
  repeat' first | exact nonnegative .. | apply add_nonneg

end Bond
end Scene
end
end HP3D.Profile
