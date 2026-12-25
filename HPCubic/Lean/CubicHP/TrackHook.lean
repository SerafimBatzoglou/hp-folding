module

public import CubicHP.TrackHookExit

/-! Two arches on opposite sides of the central column. The front
meets the ground only at the origin, leaving room for the return. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def hookFront (u t d : ℕ) :=
  Double.join (ramp u) u (Double.join (arch (-1) 1 (-1) 2 (-1) (u+1) (t-1)) (t-1)
    (Double.join (fun _ => (0,2,-1)) t (arch 1 2 1 1 (-1) (t+1) (d-1))))

def hookPath (u t d n : ℕ) := Double.join (hookFront u t d) (d-1) (hookExit d n)

def BelowFloor (p : Site) :=
  X p ≤ Y p ∧ 0 ≤ X p+Y p ∧ X p+Y p ≤ 3 ∧ (Z p ≤ -1 ∨ Y p = 0 ∧ Z p ≤ 0)

structure Hooked (u t d n : ℕ) : Prop where
  base : Returning u d n
  enter : u+3 ≤ t
  odd : t%2 = 1
  leave : t+3 ≤ d

namespace Hooked
variable {u t d n : ℕ} (v : Hooked u t d n)
include v

theorem front : Arc (hookFront u t d) 0 (d-1) (0,0,0) (1,1,-1) BelowFloor := by
  have := v.base.even
  have := v.base.middle
  have := v.enter
  have := v.odd
  have := v.leave
  have a := arch_arc (-1) 1 (-1) 2 (-1) (a := u+1) (b := t-1)
    (by omega) (by omega) (by decide)
  have b := arch_arc 1 2 1 1 (-1) (a := t+1) (b := d-1)
    (by omega) (by omega) (by decide)
  have c := (Arc.one t (0,2,-1)).chain b rfl (by decide)
    (by intro p x y; rw [x] at y; revert y; unfold Columns; decide)
  have f := a.chain c (by omega) (by decide) (by
    intro p x y
    unfold Columns at x
    rcases y with rfl|h
    · simp [X] at x
    unfold Columns at h; omega)
  have r := (ramp_arc v.base.first v.base.even).chain f rfl (by decide) (by
    intro p x y
    rcases y with h|rfl|h
    · unfold Columns at h; omega
    · simp [X,Y,Z] at x
    unfold Columns at h; omega)
  apply r.region
  intro p x
  unfold BelowFloor
  simp only [Columns] at x
  rcases x with h|h|rfl|h <;> first | decide | omega

theorem exit : Arc (hookExit d n) d n (1,1,0) (2,2,0) FloorSpace := by
  have := v.base.middle
  have := v.base.endEven
  exact hook_exit_arc v.base.long (by omega)

omit v in
theorem onFloorArc {f : Line} (r : Arc f 0 (d-1) (0,0,0) (1,1,-1) BelowFloor)
    (p : 1 ≤ d) (a : Returning u d n) :
    Arc (Double.join f (d-1) (hookExit d n)) 0 n (0,0,0) (2,2,0)
      (fun x => BelowFloor x ∨ FloorSpace x) := by
  have := a.middle
  have := a.endEven
  apply r.chain (hook_exit_arc a.long (by omega)) (by omega) (by decide)
  intro q x y
  unfold BelowFloor at x
  rcases y with h|rfl
  · unfold OnFloor at h; omega
  simp [diag,X,Y,Z] at x

omit v in
theorem onFloorZone {f : Line} (r : Arc f 0 n (0,0,0) (2,2,0)
    (fun x => BelowFloor x ∨ FloorSpace x)) (free : Bool) {i : ℕ} (l : i < n) :
    Slab 2 free (f i) := by
  have m : f i ≠ diag 2 := fun e =>
    l.ne (r.run.simple _ l.le _ le_rfl (e.trans r.stop.symm))
  have p := r.mem i (Nat.zero_le _) l.le
  generalize f i = q at m p ⊢
  rcases p with a|b|rfl
  · unfold BelowFloor at a
    exact ⟨by omega,by omega,by omega,.inl (by omega)⟩
  · unfold OnFloor at b
    exact ⟨by omega,by omega,by omega,.inl (by omega)⟩
  contradiction

theorem arc : Arc (hookPath u t d n) 0 n (0,0,0) (2,2,0)
    (fun p => BelowFloor p ∨ FloorSpace p) :=
  onFloorArc v.front (by have := v.leave; omega) v.base

theorem zone (free : Bool) {i : ℕ} (l : i < n) : Slab 2 free (hookPath u t d n i) :=
  onFloorZone v.arc free l

theorem sites :
    let f := hookPath u t d n
    f 0 = (0,0,0) ∧ f u = (0,1,-1) ∧ f t = (0,2,-1) ∧ f (d-1) = (1,1,-1) ∧
    f d = (1,1,0) ∧ f (d+1) = (0,1,0) ∧ f (n-1) = (1,2,0) := by
  have := v.enter
  have := v.leave
  have := v.base.long
  have := v.base.middle
  have := v.base.endEven
  refine ⟨v.arc.start,?_,?_,?_,?_,?_,?_⟩
  · rw [hookPath,Double.join_left _ _ (by omega),hookFront,Double.join_left _ _ le_rfl]
    exact (ramp_arc v.base.first v.base.even).stop
  · rw [hookPath,Double.join_left _ _ (by omega),hookFront,Double.join_right _ _ (by omega),
      Double.join_right _ _ (by omega),Double.join_left _ _ le_rfl]
  · rw [hookPath,Double.join_left _ _ le_rfl]; exact v.front.stop
  · rw [hookPath,Double.join_right _ _ (by omega)]; exact v.exit.start
  · rw [hookPath,Double.join_right _ _ (by omega)]
    exact hook_exit_next v.base.long (by omega)
  rw [hookPath,Double.join_right _ _ (by omega),hookExit,Double.join_right _ _ (by omega),
    Double.join_left _ _ le_rfl]

end Hooked
end CubicHP.Ratio.Slide.Board
