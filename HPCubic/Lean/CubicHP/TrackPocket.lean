module

public import CubicHP.TrackReturnTime

/-! One of the two edges at depth one can be extended. Only one
of them may use the shared column below depth one. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def pocket (u c d : ℕ) : Line :=
  if c = u+4 then
    Double.join (fun _ => (0,2,-1)) (u+3) (arch 1 2 1 1 (-1) c (d-1))
  else
    Double.join (arch 0 2 1 2 (-1) (u+3) c) c (fun _ => (1,1,-1))

def UnderCorner (p : Site) :=
  (X p = 0 ∧ Y p = 2 ∨ X p = 1 ∧ (Y p = 1 ∨ Y p = 2)) ∧ Z p ≤ -1

structure Notch (u c d : ℕ) : Prop where
  room : 2 ≤ u
  even : u%2 = 0
  gap : u+4 ≤ c
  mid : c%2 = 0
  tail : c+2 ≤ d
  last : d%2 = 0
  one : c = u+4 ∨ d = c+2

namespace Notch
variable {u c d : ℕ} (v : Notch u c d)
include v

theorem pocket_arc :
    Arc (pocket u c d) (u+3) (d-1) (0,2,-1) (1,1,-1) UnderCorner ∧
    pocket u c d c = (1,2,-1) := by
  obtain ⟨_,e,l,m,r,h,g⟩ := v
  unfold pocket
  split <;> rename_i k
  · have a := arch_arc 1 2 1 1 (-1) (a := c) (b := d-1) (by omega) (by omega) (by decide)
    have b := (Arc.one (u+3) (0,2,-1)).chain a (by omega) (by decide) (by
      intro p t s; rw [t] at s; revert s; unfold Columns; decide)
    constructor
    · apply b.region
      intro p y
      rcases y with rfl|z
      · unfold UnderCorner; decide
      unfold Columns at z; unfold UnderCorner; omega
    rw [Double.join_right _ _ (by omega)]
    exact a.start
  have a := arch_arc 0 2 1 2 (-1) (a := u+3) (b := c) (by omega) (by omega) (by decide)
  have b := a.chain (Arc.one (d-1) (1,1,-1)) (by omega) (by decide) (by
    intro p t s; rw [s] at t; revert t; unfold Columns; decide)
  constructor
  · apply b.region
    intro p y
    rcases y with z|rfl
    · unfold Columns at z; unfold UnderCorner; omega
    unfold UnderCorner; decide
  rw [Double.join_left _ _ le_rfl]
  exact a.stop

end Notch
end CubicHP.Ratio.Slide.Board
