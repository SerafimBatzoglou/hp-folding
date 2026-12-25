import SquareHP

/-! Small folds and a control showing the parity split is essential. -/
namespace SquareHP.Sanity
open Letter

def short : Word := [P,H,P,P,H,P]

def shortPos (i : Idx short) : Site :=
  [(-1,0),(0,0),(1,0),(1,1),(0,1),(-1,1)].get i

def hook : Fold short where
  pos := shortPos
  unique := by unfold Function.Injective; decide +kernel
  step := by decide +kernel

theorem cap : Capped short := by unfold Capped; decide +kernel
theorem priv : PrivateP short := by unfold PrivateP; decide +kernel
theorem split : SplitAt short 3 := by unfold SplitAt; decide +kernel

example : hook.score = 1 := by decide +kernel
example : (line short).score = 0 := by decide +kernel
example : hook.graph.IsAcyclic := hook.forest split cap priv

example : optimum short = 1 := by
  have h := (best_exists short).choose.cross_bound true
  have nh : (side short true).card = 1 := by decide +kernel
  rw [nh,show (side short (!true)).card = 1 by decide +kernel] at h
  have low := hook.le_optimum
  rw [show hook.score = 1 by decide +kernel] at low
  exact le_antisymm h low

example : optimum [] = 0 := by
  have h := score_bound (best_exists []).choose
  have n : (hs []).card = 0 := by decide +kernel
  rw [n] at h
  exact Nat.eq_zero_of_le_zero h

-- Adjacent H letters contribute no score when consecutive on the backbone.
example : (line [H,H]).score = 0 := by decide +kernel

def cycleWord : Word := [P,H,P,P,H,P,P,H,P,P,H,P]

def cyclePos (i : Idx cycleWord) : Site :=
  [(-1,0),(0,0),(0,-1),(1,-1),(1,0),(2,0),(2,1),(1,1),(1,2),(0,2),(0,1),(-1,1)].get i

def ring : Fold cycleWord where
  pos := cyclePos
  unique := by unfold Function.Injective; decide +kernel
  step := by decide +kernel

theorem ringCap : Capped cycleWord := by unfold Capped; decide +kernel
theorem ringPrivate : PrivateP cycleWord := by unfold PrivateP; decide +kernel

example : ring.score = 4 := by decide +kernel

theorem ring_no_split (k : ℕ) : ¬ SplitAt cycleWord k := by
  intro s
  apply ring.no_square s (0,0)
  · exact ⟨⟨1,by decide⟩,by decide +kernel,rfl⟩
  · exact ⟨⟨4,by decide⟩,by decide +kernel,rfl⟩
  · exact ⟨⟨10,by decide⟩,by decide +kernel,rfl⟩
  · exact ⟨⟨7,by decide⟩,by decide +kernel,rfl⟩

example : ¬ ring.graph.IsAcyclic := by
  intro h
  have eq := h.ncard_edgeSet_add_card_connectedComponent
  have n : Nat.card (HPos cycleWord) = 4 := by
    have t : Nat.card (HPos cycleWord) = (hs cycleWord).card :=
      Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
    rw [t]
    decide +kernel
  rw [ring.edge_count, n, show ring.score = 4 by decide +kernel] at eq
  let i : HPos cycleWord := ⟨⟨1,by decide⟩,by decide +kernel⟩
  have : Nonempty ring.graph.ConnectedComponent := ⟨ring.graph.connectedComponentMk i⟩
  have p : 0 < Nat.card ring.graph.ConnectedComponent := Nat.card_pos
  omega

end SquareHP.Sanity

namespace SquareHP.Sanity
open Letter

def sample : Spacers 2 2 where
  lead := 1
  gap i := if i = 1 then 3 else 4
  left := by decide
  wide := by intro i _; split <;> omega
  odd := by intro i _; split <;> omega

example : sample.word = [P,H,P,P,P,H,P,P,H,P,P,P,H,P,P,P,P] := by decide +kernel

def sizes : Rails.Size := ⟨1,1,by decide,by decide⟩

def schedule : sizes.Schedule where
  lead := 2
  intra _ j := 4 + 2*j
  join t := if t = 10 then 7 else 6
  positive := by decide
  ordinary := by intro _ _ _ _; omega
  exterior := by intro _ _; split <;> omega
  orientation := by intro t _; split <;> omega

example : schedule.distance 0 = 4 := by decide +kernel
example : schedule.distance 2 = 8 := by decide +kernel
example : schedule.distance (sizes.firstH-1) = 7 := by decide +kernel
example : schedule.distance sizes.firstH = 4+2*(sizes.width 19-2) := by decide +kernel
example : schedule.distance (sizes.start 12-2) = 4 := by decide +kernel
example : schedule.distance (sizes.firstH+sizes.secondH-1) = 6 := by decide +kernel

end SquareHP.Sanity

namespace SquareHP.Sanity

def longHook : Spacers 1 1 where
  lead := 20
  gap i := if i = 0 then 3 else 20
  left := by decide
  wide := by intro i _; split <;> omega
  odd := by intro i _; split <;> omega

example : Tailed longHook.word :=
  longHook.tailed (L := 4) (by decide) (by decide +kernel) (by decide) (by decide)

end SquareHP.Sanity

namespace SquareHP.Sanity
open Rails.Size

example : Program.lowerRow 9 = 18 := by decide +kernel
example : Program.lowerRow 11 = 17 := by decide +kernel
example : Program.lowerRow 19 = 1 := by decide +kernel

def plain : sizes.Program where
  intra _ _ := 4
  ordinary := by intros; decide
  S := 4
  evenS := by decide

example {s : Rails.Size} (B : s.Program) : B.schedule.join 10 = 2*B.R + 1 := by
  change (if 10 < 20 then B.outside 10 else B.tail) = _
  rw [ite_eq_left (by decide),Program.outside,ite_eq_left rfl]

example {s : Rails.Size} (B : s.Program) : B.schedule.join 20 = B.tail := by
  change (if 20 < 20 then B.outside 20 else B.tail) = _
  rw [ite_eq_right (by decide)]

example : plain.S = 4 := by decide +kernel

end SquareHP.Sanity

namespace SquareHP.Sanity
open Rails

-- Independent endpoints for the first and last groups of the four-group rail.
example : kindAt 4 0 = .link := by decide +kernel
example : kindAt 4 10 = .move 0 false := by decide +kernel
example : kindAt 4 18 = .code 0 0 := by decide +kernel
example : kindAt 4 29 = .move 0 true := by decide +kernel
example : kindAt 4 31 = .active 0 false := by decide +kernel
example : kindAt 4 33 = .active 0 true := by decide +kernel
example : kindAt 4 130 = .active 3 false := by decide +kernel
example : kindAt 4 132 = .active 3 true := by decide +kernel
example : kindAt 4 153 = .code 4 3 := by decide +kernel
example : kindAt 4 161 = .move 4 true := by decide +kernel
example : kindAt 4 163 = .plain := by decide +kernel
example : kindAt 4 165 = .plain := by decide +kernel
example : kindAt 4 171 = .link := by decide +kernel

end SquareHP.Sanity

namespace SquareHP.Sanity
open Quadrant

-- Factor 75, with one displacement exactly the sum of the outer reaches.
example : Square (true,false) (0,0) 30000 75 (29250,-300) ∧
    Square (false,false) (29640,0) 400 1 (29250,-300) := by
  simp [Square,Inside,oriented]

example : ¬ Inside false 29641 400 1 29250 := by
  simp [Inside,oriented]

end SquareHP.Sanity

namespace SquareHP.Sanity

-- The horizontal ray correction acts at the right side only.
example : Flux.jump (SquareHP.cap (0,0) 3 (3,1)) (-2,1) (-1,1) = 1 := by decide +kernel
example : Flux.jump (SquareHP.cap (0,0) 3 (-3,1)) (-2,1) (-1,1) = 0 := by decide +kernel

-- The coordinate rule handles both signs of each axis and a transverse error.
example : readAxis (-2,3) (12,4) = (1,0) := by decide +kernel
example : readAxis (-2,3) (-8,1) = (-1,0) := by decide +kernel
example : readAxis (-2,3) (1,7) = (0,1) := by decide +kernel
example : readAxis (-2,3) (-1,-1) = (0,-1) := by decide +kernel

end SquareHP.Sanity

namespace SquareHP.Sanity
open Strip

-- Dominant negative y with positive transverse x. Use the origin as base.
example : (Wall.Chart.read (0,0) (1,-30) (7,1)).locate 1 (3,-4) = (904,3) := by
  decide +kernel
example : (Wall.Chart.read (0,0) (-30,1) (1,-7)).locate 1 (-4,-3) = (904,3) := by
  decide +kernel

-- Deliberately ambiguous input to the home selector. The projections
-- test choice and deletion only, independently of geometric validity.
def samples (i : ℕ) : Strip.Section :=
  if i = 0 then ⟨0,6,0,0⟩ else if i = 1 then ⟨4,10,0,0⟩ else ⟨4,6,0,0⟩

example : Frames.home {1,0} ∅ samples 1 2 = 0 := by decide +kernel
example : Frames.home {1,0} {0} samples 1 2 = 1 := by decide +kernel
example : Frames.home {1,0} {0,1} samples 1 2 = 2 := by decide +kernel
example : 2 ∈ Frames.free {2} {1,0} ∅ samples 2 := by decide +kernel
example : 2 ∉ Frames.free {2} {1,0} ∅ samples 1 := by decide +kernel

end SquareHP.Sanity

namespace SquareHP.Sanity
open Strip

-- A path of violations. The last pair in the list is examined first.
-- The two deleted endpoints include the shared vertex, so 0 survives.
example : (Sweep.scan (fun _ _ => False) [(0,1),(1,2)]).card = 2 := by decide +kernel
example : 0 ∉ Sweep.scan (fun _ _ => False) [(0,1),(1,2)] := by decide +kernel

-- One bad diagonal and no other indices. The surviving test uses a
-- radius-1 square at (1,1). Moving it a unit left violates containment.
def toy (x : ℤ) :=
  repair 1 (fun _ => 1) (fun _ _ => 1) (fun _ _ => (x,1)) (fun _ => (1,0)) 10 1 0

example : (toy 1).card = 0 := by decide +kernel
example : (toy 0).card = 1 := by decide +kernel

-- The pair test admits exact tangency and rejects one unit of overlap.
def duo (x : ℤ) :=
  repair 2 (fun _ => 1) (fun _ _ => 1)
    (fun i _ => if i = 0 then (1,1) else (x,1)) (fun _ => (1,0)) 10 1 0

example : (duo 3).card = 0 := by decide +kernel
example : (duo 2).card = 2 := by decide +kernel

-- Check turn signs against explicit edge counts. The left outermost
-- lane at one turn is the innermost at the opposite turn.
open Draw
example : leftCost 600 400 500 520 0 = 412 ∧ rightCost 1400 1600 520 540 0 = 428 :=
  by decide +kernel
example : leftCost 600 400 500 520 4 = 428 ∧ rightCost 1400 1600 520 540 4 = 412 :=
  by decide +kernel
example : loopLength 600 1400 400 1600 500 540 800 = 1640 := by decide +kernel

-- The higher entrance lane bends farther in. Its vertical cannot
-- cut the lower lane's upper run at x = 22.
example : Dip.zone 0 70 20 50 0 30 2 (22,30) ∧
    ¬ Dip.zone 0 70 20 50 0 30 (-2) (22,30) := by
  unfold Dip.zone horiz vert
  decide +kernel

end SquareHP.Sanity

namespace SquareHP.Sanity
open Draw

-- Physical lane 4 at the last descent starts two units above center
-- and continues two units to the east. Check the reflected costs
-- against lengths from the actual intersections of these lines.
example : mirrorX (westPort (-600) 990 0) = (600,992) ∧
    mirrorX (southPort (-1000) 650 0) = (1002,650) := by decide +kernel
example : arrivalCost (-600) (-1000) 990 810 800 650 (4-4) =
    (1002-600)+(992-810)+(800-650) ∧
    entryCost (-1000) (-1150) 630 410 400 250 (4-4) =
    (630-410)+(400-252)+(1150-1002) := by decide +kernel
example : arrivalCost (-600) (-1000) 990 810 800 650 (4-0) =
    (998-600)+(988-810)+(800-650) ∧
    entryCost (-1000) (-1150) 630 410 400 250 (4-0) =
    (630-410)+(400-248)+(1150-998) := by decide +kernel
-- Failing to exchange the two outer lanes would give a wrong length.
example : arrivalCost (-600) (-1000) 990 810 800 650 4 ≠
    (1002-600)+(992-810)+(800-650) := by decide +kernel

end SquareHP.Sanity

namespace SquareHP.Sanity
open Letter
-- The same two-letter instance permits an out-of-plane move under
-- the companion parser. The square verifier must reject that answer.
example : (CubicHP.Direction.decode (Binary.liftWord [H,H]) [1,0,0]).isSome = true ∧
    (Binary.decode [H,H] [1,0,0]).isSome = false := by decide +kernel

-- Empty input, a missing bit, and an immediate return to the origin.
example : (Binary.decode [] []).isSome = true ∧
    (Binary.decode [H,H] [0,1]).isSome = false ∧
    (Binary.decode [H,P,H] [0,0,0,0,0,1]).isSome = false := by decide +kernel

-- East, north, west. Four H sites have one nonconsecutive contact.
example : (Binary.instanceOf [H,H,H,H]).value [0,0,0,0,1,0,0,0,1] = 1 := by decide +kernel

end SquareHP.Sanity
