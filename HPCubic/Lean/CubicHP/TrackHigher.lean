module

public import CubicHP.TrackHookTime

/-! Moving the selected H to the preceding interval needs a second
layer below the ground. The ground hook stays unchanged. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def higherStart (t u : ℕ) :=
  Double.join (Double.join (fun i => ((0,0,-(i:ℤ)) : Site)) 1
    (arch 0 0 0 1 (-2) 2 t)) t (Double.join (zig (-1) 1 (-2) (-1) (t+1) (u-1))
      (u-1) (fun _ => (0,1,-1)))

def higherFront (t u d : ℕ) :=
  via (higherStart t u) u (arch 0 2 1 2 (-1) (u+1) (d-1-1)) (d-1) (fun _ => (1,1,-1))

def higher (t u d n : ℕ) := Double.join (higherFront t u d) (d-1) (hookExit d n)

structure Higher (t u d n : ℕ) : Prop where
  base : Returning u d n
  enter : 3 ≤ t
  odd : t%2 = 1
  leave : t+3 ≤ u

namespace Higher
variable {t u d n : ℕ} (v : Higher t u d n)
include v

theorem start : Arc (higherStart t u) 0 u (0,0,0) (0,1,-1)
    (fun p => BelowFloor p ∧ X p ≤ 0 ∧ X p+Y p ≤ 1) := by
  have := v.enter
  have := v.odd
  have := v.leave
  have := v.base.even
  have r : Arc (fun i => ((0,0,-(i:ℤ)) : Site)) 0 1 (0,0,0) (0,0,-1)
      (fun p => p = ((0,0,0) : Site) ∨ p = ((0,0,-1) : Site)) := by
    refine ⟨⟨by decide,?_,?_,?_⟩,rfl,rfl⟩
    · intro i l h; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> decide
    · intro i l h; rw [show i = 0 by omega]; decide
    intro i _ _ j _ _ e; simp at e; exact e
  have a := arch_arc 0 0 0 1 (-2) (a := 2) (b := t) (by omega) (by omega) (by decide)
  have b := zig_arc (-1) 1 (-2) (-1) (a := t+1) (b := u-1) (by omega) (by omega) (by decide)
  have c := r.chain a rfl (by decide) (by
    intro p x y; rcases x with rfl|rfl <;> simp [Columns,X,Y,Z] at y)
  have e := b.chain (Arc.one u (0,1,-1)) (by omega) (by decide)
    (by intro p x y; rw [y] at x; revert x; unfold Steps; decide)
  have f := c.chain e rfl (by decide) (by
    intro p x y
    rcases y with h|rfl
    · unfold Steps at h
      rcases x with (rfl|rfl)|q
      · simp [X] at h
      · simp [X] at h
      unfold Columns at q; omega
    revert x; unfold Columns; decide)
  apply f.region
  intro p x
  unfold BelowFloor
  rcases x with ((rfl|rfl)|m)|m|rfl
  · decide
  · decide
  · unfold Columns at m; omega
  · unfold Steps at m; omega
  decide

theorem front : Arc (higherFront t u d) 0 (d-1) (0,0,0) (1,1,-1) BelowFloor := by
  have := v.base.even
  have := v.base.middle
  have := v.base.gap
  have f (l : u+1 < d-1) :=
    arch_arc 0 2 1 2 (-1) (a := u+1) (b := d-1-1) (by omega) (by omega) (by decide)
  have h := v.start.via (Arc.one (d-1) (1,1,-1)) (by omega) f
    (by decide) (by decide) (by decide)
    (by intro p x y; unfold Columns at y; omega)
    (by intro p x y; rw [y] at x; simp [X] at x)
    (by intro p x y; rw [y] at x; revert x; unfold Columns; decide)
  apply h.region
  intro p x
  rcases x with q|q|rfl
  · exact q.1
  · unfold Columns at q; unfold BelowFloor; omega
  unfold BelowFloor; decide

theorem arc : Arc (higher t u d n) 0 n (0,0,0) (2,2,0)
    (fun p => BelowFloor p ∨ FloorSpace p) :=
  Hooked.onFloorArc v.front (by have := v.base.gap; omega) v.base

end Higher
end CubicHP.Ratio.Slide.Board
