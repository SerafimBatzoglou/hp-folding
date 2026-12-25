module
public import TriAPX.RowFeet

/-! The final, unmodified row. Left and right coordinates here are
relative to the wall midpoint, so the common R/2 cancels. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions)

def floorL := -P.outward P.q-P.turns.span false-10
def floorR := P.Z+P.outward (P.q+1)-10
def floorY := P.height (P.q+1)

theorem floorCoords :
    P.turns.footL = P.R/2+P.floorL ∧ P.turns.footR = P.R/2+P.floorR := by
  unfold Anchors.Turns.footL Anchors.Turns.footR floorL floorR
  rw [P.lastGap.1,P.lastGap.2]
  constructor <;> ring

private theorem margins {M T Z w a b s y l : ℤ}
    (p : 10 ≤ M) (u : T ≤ M) (v : 4 ≤ l)
    (f : 30*M ≤ a ∧ a+10*M ≤ w) (g : 30*M ≤ b ∧ b+10*M ≤ w)
    (e : 100 ≤ T) (d : 0 ≤ s) (c : s ≤ T)
    (h : -(4*M) < y) (k : y+l ≤ -2*M-2*T) :
    -w < -a-s-10 ∧ -a-s-10 < -25*M ∧ Z+25*M < Z+b-10+y+1 ∧
    Z+b-10 < Z+w ∧ -(4*M) < y ∧ y < -1 ∧ y ≤ -2*M-2*T := by omega

theorem floorRoom :
    -P.west < P.floorL ∧ P.floorL < -25*P.M ∧ P.Z+25*P.M < P.floorR+P.floorY+1 ∧
    P.floorR < P.east ∧ -P.H < P.floorY ∧ P.floorY < -1 ∧
    P.floorY ≤ -2*P.M-2*P.T := by
  have s := P.turns.short false P.spacing.2.2.2
  exact margins (P.room.1.trans (P.buffer.2.1.trans (P.buffer.2.2.1.trans P.buffer.2.2.2.2)))
    P.buffer.2.2.2.2 P.layerFit.1 (P.turnBound (Nat.le_succ _)) (P.turnBound le_rfl)
    s.1 s.2.1 (s.2.2.1.trans (by have := s.2.2.2; have := s.1; omega))
    (P.inside le_rfl).1 (P.rowHeights le_rfl).1

theorem floorWide : P.floorL < P.floorR+P.floorY+1 := by
  have := P.floorRoom
  have := P.distances.2.1
  have := P.room
  omega

def floorWalk : RowWalk where
  y := P.floorY
  l := P.floorL
  r := P.floorR
  low := P.floorRoom.2.2.2.2.2.1
  space := P.floorWide
  body := Across.flat _ P.floorWide.le

def floorPath := P.floorWalk.path

theorem floorEnds :
    P.floorPath.start = (P.floorL,-1) ∧ P.floorPath.finish = (P.floorR,-1) :=
  P.floorWalk.ends

theorem floorLen : P.floorPath.len = P.turns.floorSteps P.M P.T P.q := by
  change -1-P.floorY+(P.floorR+P.floorY+1-P.floorL)+(-1-P.floorY) = _
  rw [Anchors.Turns.floorSteps,P.floorCoords.1,P.floorCoords.2,floorY,height,
    Int.natCast_succ]
  ring

theorem floorParts {z : Site} (h : P.floorPath.visits z) :
    (z.1 = P.floorL ∧ P.floorY ≤ z.2 ∧ z.2 ≤ -1) ∨
    (P.floorL ≤ z.1 ∧ z.1 ≤ P.floorR+P.floorY+1 ∧ z.2 = P.floorY) ∨
    (z.1-z.2 = P.floorR+1 ∧ P.floorY ≤ z.2 ∧ z.2 ≤ -1 ∧
      P.floorR+P.floorY+1 ≤ z.1 ∧ z.1 ≤ P.floorR) := by
  rcases P.floorWalk.parts h with m|m|m
  · exact Or.inl (P.floorWalk.downSites m)
  · exact Or.inr (Or.inl (Across.flatSites P.floorWide.le m))
  exact Or.inr (Or.inr (P.floorWalk.diagonal m))

theorem floorInside {z : Site} (h : P.floorPath.visits z) :
    -P.west < z.1 ∧ z.1 < P.east ∧ -P.H < z.2 ∧ z.2 ≤ -1 ∧
    (z.2 = -1 → z = P.floorPath.start ∨ z = P.floorPath.finish) := by
  have := P.floorParts h
  have := P.floorRoom
  have := P.floorWide
  rw [P.floorEnds.1,P.floorEnds.2]
  simp only [Prod.ext_iff]
  omega

end TriAPX.Patch.Dimensions
