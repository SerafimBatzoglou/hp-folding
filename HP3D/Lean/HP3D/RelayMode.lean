module

public import HP3D.IntactPair

/-! Read the actual instruction at a successful request. The proactive handoff of a matched loan cannot change it. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Assembly
open Relay Trade Run EvenRun Transfer Extension

open Mode
abbrev above (z : Scene) := below.inverse.go z
def liftable (z : Scene) := F z ∧ ¬M (low z) ∧ ¬M (p (low z))
def launch (z : Scene) := liftable z ∧ ¬D (above z)
def transit (z : Scene) := Late z ∧ ¬M (low z) ∧ ¬M (p (low z))
def orderAt (z : Scene) := Endcap.policy z.fits z.i.1 z.i.2
def lineAt (z : Scene) := Endcap.row z.fits z.i.1

theorem asking_at : ∀ᶠ z in bulk, ∀ i, At z i →
    (asking (z.s.size z.i.1) (z.s.unmatched z.a z.r z.i.1) i = true ↔ D z) := by
  filter_upwards [interior] with z v i h
  have hk := (index_ok v).1
  simp [ask_lookup z.fits hk (inner_ok v).1 h.1 h.2,internal hk (inner_ok v) h.2,D,sees]

theorem mode_at : ∀ᶠ z in bulk, ∀ i, At z i →
    (lineAt z).mode i =
      if Release.owner z.fits z.i.1 i then Mode.cross else if D z then orderAt z else stay := by
  filter_upwards [interior,asking_at] with z v d i h
  rw [lineAt,Endcap.row,Line.Switch.move_eq]
  congr 1
  rw [at_row z.fits _ (index_ok v).1]
  change Patch.choose _ _ _ _ _ _ = _
  unfold Patch.choose
  rw [h.2]
  by_cases e : D z
  · rw [ite_eq_left ((d i h).mpr e),ite_eq_left e]; rfl
  rw [ite_eq_right (mt (d i h).mp e),ite_eq_right e]

theorem requested : ∀ᶠ z in bulk, D z → ∀ i, At z i → (lineAt z).mode i = orderAt z := by
  filter_upwards [interior,asking_at,mode_at] with z v d t e i h
  have n : ¬Release.owner z.fits z.i.1 i := by
    intro g
    obtain ⟨_,_,b⟩ := Line.spare_info g.2.1
    rw [Line.miss,sized z.fits _ (index_ok v).1,at_row z.fits _ (index_ok v).1] at b
    exact Bool.noConfusion (b.symm.trans ((d i h).mpr e))
  rw [t i h,ite_eq_right n,ite_eq_left e]

theorem lift_order : ∀ᶠ z in bulk, liftable z → orderAt z = Mode.lifted := by
  filter_upwards [Scene.lifted,below.via empty_iff] with z v a h
  have k : canLift z.s z.a z.r z.i.1 z.i.2 := v.mpr ⟨h.1,a.mpr h.2⟩
  have n : ¬Endcap.extension z.fits z.i.1 z.i.2 := fun e => e.1.2.2.2.1 h.1
  rw [orderAt,Endcap.policy,ite_eq_right n,Release.lifts,lifted_iff]
  exact k

theorem cross_order : ∀ᶠ z in bulk, transit z → orderAt z = Mode.cross := by
  filter_upwards [interior,late_no_head,target_read] with z v l a h
  have u := l h.1
  have m := h.2.1
  rw [low,M,a,Bool.not_eq_true] at m
  have t : receives z.s z.a z.r z.i.1 z.i.2 :=
    ⟨active_ok v,(inner_ok v).1,.inl m⟩
  have b : ¬canLift z.s z.a z.r z.i.1 z.i.2 := fun e => u e.1.2.2.1
  have c : ¬canPass z.s z.a z.r z.i.1 z.i.2 := fun e => u e.1.2.2.1
  simp [orderAt,Endcap.policy,Release.order,instructions,b,c,t]

end Assembly
end Scene
end
end HP3D.Profile
