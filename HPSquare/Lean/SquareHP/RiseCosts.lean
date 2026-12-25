module

public import SquareHP.BendBounds

/-! Edge counts on the initial rise, in coordinates rotated by half
    a turn. The first 3422 edges are already paid by ordinary gaps. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance)

def portY := 25*A.s.unitZ
def riseY := 35*A.s.unitZ

def upCost := arrivalCost (-3422) (-A.turnL) (-A.portY)
  (-(28*A.s.unitZ)) (-(29*A.s.unitZ)) (-A.riseY)
def upTail := entryCost (-A.turnL) (-A.trainW) (-A.riseY-A.markDrop)
  (-(39*A.s.unitZ)) (-(40*A.s.unitZ)) (-A.s.frameY)

theorem end_scale :
    3422 < A.s.unitZ ∧ 2 ≤ A.s.lambdaZ/16 ∧ A.s.lambdaZ/16 < A.s.unitZ ∧
    A.s.slack < A.s.lambdaZ/16 := by
  have := A.s.slack_gap
  have l : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  omega

theorem rise_lengths (r : ℕ) (i : r ≤ 4) :
    (A.upCost r:ℤ) = 409*A.s.unitZ-3422-2*((r:ℤ)-2) ∧
    (A.upTail r:ℤ) = A.s.frameY-36*A.s.unitZ-A.markDrop+A.trainW-A.turnL+2*((r:ℤ)-2) := by
  have := A.end_scale
  have := A.short_drop
  have := A.levels_room
  unfold upCost upTail arrivalCost entryCost turnL trainW riseY portY
  omega

theorem rise_small : A.Small A.upCost 10000 ∧ A.Small A.upTail 10000 := by
  have a := A.length_floor
  have b := A.levels_room
  have t := A.mark_even
  have h := A.s.frame_level.1
  have z := A.s.unit_even
  have u := A.short_drop.1
  constructor
  · intro r i
    have := (A.rise_lengths r i).1
    omega
  intro r i
  have e := (A.rise_lengths r i).2
  unfold trainW turnL at e
  omega

theorem rise_fans :
    (∃ n S, Fall (-A.turnL) (-(28*A.s.unitZ)) (-(29*A.s.unitZ)) (A.s.lambdaZ/16) n S ∧
      ∀ r, r ≤ 4 → A.upCost r+n r = A.s.J.toNat) ∧
    (∃ n S, Fall (-A.turnL) (-(39*A.s.unitZ)) (-(40*A.s.unitZ)) (A.s.lambdaZ/16) n S ∧
      ∀ r, r ≤ 4 → A.upTail r+n r = A.s.J.toNat) := by
  constructor
  · have w := A.outside_fan A.rise_small.1 (-A.turnL) (-(28*A.s.unitZ))
    rwa [show -(28*A.s.unitZ)-A.s.unitZ = -(29*A.s.unitZ) by omega] at w
  have w := A.outside_fan A.rise_small.2 (-A.turnL) (-(39*A.s.unitZ))
  rwa [show -(39*A.s.unitZ)-A.s.unitZ = -(40*A.s.unitZ) by omega] at w

end SquareHP.Rails.Instance
