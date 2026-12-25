module
public import TriAPX.WallPiece

/-! Geometry of the return from A to the corner patch. Include both
verticals and the last ten westward steps into the corner row. -/
@[expose] public section
namespace TriAPX.Patch

def roofBox (l r y : ℤ) (z : Site) :=
  l ≤ z.1 ∧ z.1 ≤ r ∧ y ≤ z.2 ∧ z.2 ≤ y+1 ∧
    (z.1 = l ∨ z.1 = r → z.2 = y)

structure WestRoof (m r y c d : ℤ) where
  width : c+10 < m
  height : r+1 < y
  wall : Piece (m,r) (c+10,r) d (roofBox (c+10) m r)

namespace WestRoof
variable {m r y c d : ℤ} (W : WestRoof m r y c d)

def drop := (Piece.vertical m (show r ≤ y by have := W.height; omega)).reverse

def first := W.drop.join W.wall (by
  intro z a b
  rw [Prod.ext_iff]
  exact ⟨a.1,b.2.2.2.2 (Or.inr a.1)⟩)

def up := Piece.vertical (c+10) (show r ≤ y by have := W.height; omega)

def second := W.first.join W.up (by
  intro z a b
  rw [Prod.ext_iff]
  rcases a with p|p
  · have := W.width; omega
  exact ⟨b.1,p.2.2.2.2 (Or.inl b.1)⟩)

def last (c y : ℤ) := (Piece.horizontal y (show c ≤ c+10 by omega)).reverse

def all := W.second.join (last c y) (by
  intro z a b
  have := W.width
  rw [Prod.ext_iff]
  rcases a with (p|p)|p
  · omega
  · unfold roofBox at p; omega
  omega)

theorem size : W.all.path.len = y-r+d+(y-r)+10 := by
  rw [Piece.len]; ring

theorem bounds {z : Site} (mbr : W.all.path.visits z) :
    c ≤ z.1 ∧ z.1 ≤ m ∧ r ≤ z.2 ∧ z.2 ≤ y ∧ (z.1 = c → z.2 = y) := by
  have u := W.all.sites mbr
  have := W.width
  have := W.height
  rcases u with ((p|p)|p)|p
  · omega
  · unfold roofBox at p; omega
  · omega
  omega

theorem read {s : ℤ} {z : Site} (a : W.wall.path.Shows s z) :
    W.all.path.Shows (y-r+s) z := by
  unfold all second first
  apply Piece.keep
  apply Piece.keep
  exact Piece.later _ _ _ a

end WestRoof
end TriAPX.Patch
