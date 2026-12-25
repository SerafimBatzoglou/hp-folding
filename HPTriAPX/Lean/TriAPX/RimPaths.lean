module
public import TriAPX.FarSide

/-! The remaining unmarked walks in third-frame coordinates. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions)

theorem farSide : FarSide P.R P.K (c 1 P.k) where
  wide := (P.frameRoom 1).2.1.trans (by have := (P.frameRoom 1).2.2; have := P.frame; omega)
  positive := (P.frameRoom 1).1
  high := P.frame.1

def farWall := P.farSide.all.path

theorem farEnds :
    P.farWall.start = (0,P.R-1+P.K) ∧ P.farWall.finish = (-c 1 P.k,-P.R-P.K) :=
  ⟨P.farSide.all.start,P.farSide.all.finish⟩

theorem farSites {z : Site} (m : P.farWall.visits z) :
    (z.1 = 0 ∧ P.R ≤ z.2 ∧ z.2 ≤ P.R-1+P.K) ∨
    (-P.R ≤ z.1 ∧ z.1 ≤ 0 ∧ z.2 = z.1+P.R) ∨
    (z.1 = -P.R ∧ -P.R ≤ z.2 ∧ z.2 ≤ 0) ∨
    (-P.R ≤ z.1 ∧ z.1 ≤ -w 1 P.k ∧ z.2 = -P.R) ∨
    (z.1 = -w 1 P.k ∧ -P.R-P.K ≤ z.2 ∧ z.2 ≤ -P.R) ∨
    (-w 1 P.k ≤ z.1 ∧ z.1 ≤ -c 1 P.k ∧ z.2 = -P.R-P.K) :=
  P.farSide.bounds m

def portX := P.frameScale.core.e

theorem portRoom : 0 < P.portX ∧ P.portX+1 < P.K :=
  ⟨P.frameScale.core.pos,by
    have g : 1 < P.K-P.portX := P.frameScale.core.gap
    omega⟩

def incoming :=
  (Piece.vertical (-P.portX) (show P.R+P.K ≤ P.R+2*P.K by have := P.frame; omega)).reverse.join
    (Piece.horizontal (P.R+P.K) (show -P.portX ≤ 0 by have := P.portRoom; omega))
    (fun _ v h => Prod.ext v.1 h.2.2)

def outgoing :=
  (Piece.horizontal (-P.R-P.K) P.portRoom.1.le).join
    (Piece.vertical P.portX (show -P.R-2*P.K ≤ -P.R-P.K by have := P.frame; omega)).reverse
    (fun _ h v => Prod.ext v.1 h.2.2)

def overpass :=
  Piece.horizontal (P.R+P.K) (show c 2 P.k ≤ P.R/2 by
    have g := P.frameRoom 2
    unfold w at g
    omega)

theorem incomingLen : P.incoming.path.len = P.K+P.portX := by
  rw [Piece.len]; ring

theorem outgoingLen : P.outgoing.path.len = P.K+P.portX := by
  rw [Piece.len]; ring

theorem overpassLen : P.overpass.path.len = P.R/2-c 2 P.k := P.overpass.len

end TriAPX.Patch.Dimensions
