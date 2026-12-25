module
public import TriAPX.ReturnWall

/-! The exit from A reaches the right wall, traverses its anchor
list, follows two hexagon sides and descends to the rotated B row. -/
@[expose] public section
namespace TriAPX.Patch

structure EastRoof (x r k d : ℤ) where
  left : 10 < x
  right : x < r
  high : 10 ≤ k
  wall : Piece (x,r) (r,r) d (roofBox x r r)

namespace EastRoof
variable {x r k d : ℤ} (E : EastRoof x r k d)

def lead (x r k : ℤ) :=
  Piece.horizontal (r+k) (show x-10 ≤ x by omega)

def down := (Piece.vertical x (show r ≤ r+k by have := E.high; omega)).reverse

def corner := (lead x r k).join E.down (by
  intro z a b
  exact Prod.ext b.1 a.2.2)

def across := E.corner.join E.wall (by
  intro z a b
  rcases a with t|t
  · have := E.high
    unfold roofBox at b
    omega
  exact Prod.ext t.1 (b.2.2.2.2 (Or.inl t.1)))

def side := (Piece.vertical r (show 0 ≤ r by have := E.left; have := E.right; omega)).reverse

def direct := E.across.join E.side (by
  intro z a b
  have := E.right
  simp only [Prod.ext_iff]
  rcases a with (t|t)|t
  · omega
  · omega
  unfold roofBox at t; omega)

def slope : Piece (r,0) (0,-r) r (fun z => 0 ≤ z.1 ∧ z.1 ≤ r ∧ z.2 = z.1+ -r) :=
  ((Piece.diagonal (-r) (show 0 ≤ r by have := E.left; have := E.right; omega)).reverse).label
    (by simp) (by simp) (by ring)

def around := E.direct.join E.slope (by
  intro z a b
  have := E.left
  have := E.right
  have := E.high
  simp only [Prod.ext_iff]
  rcases a with ((t|t)|t)|t
  · omega
  · omega
  · unfold roofBox at t; omega
  omega)

def tail := (Piece.vertical 0 (show -(r-1)-k ≤ -r by have := E.high; omega)).reverse

def all := E.around.join E.tail (by
  intro z a b
  have := E.left
  have := E.right
  simp only [Prod.ext_iff]
  rcases a with (((t|t)|t)|t)|t
  · omega
  · omega
  · unfold roofBox at t; omega
  · omega
  omega)

theorem size : E.all.path.len = 10+k+d+2*r+(k-1) := by
  rw [Piece.len]; ring

theorem bounds {z : Site} (m : E.all.path.visits z) :
    (x-10 ≤ z.1 ∧ z.1 ≤ r ∧ r ≤ z.2 ∧ z.2 ≤ r+k ∧ (z.1 < x → z.2 = r+k)) ∨
    (z.1 = r ∧ 0 ≤ z.2 ∧ z.2 ≤ r) ∨
    (0 ≤ z.1 ∧ z.1 ≤ r ∧ z.2 = z.1-r) ∨
    (z.1 = 0 ∧ -(r-1)-k ≤ z.2 ∧ z.2 ≤ -r) := by
  have := E.high
  have := E.right
  rcases E.all.sites m with ((((t|t)|t)|t)|t)|t
  · left; omega
  · left; omega
  · unfold roofBox at t; left; omega
  · exact Or.inr (Or.inl t)
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  exact Or.inr (Or.inr (Or.inr t))

theorem read {s : ℤ} {z : Site} (a : E.wall.path.Shows s z) :
    E.all.path.Shows (10+k+s) z := by
  rw [show 10+k+s = x-(x-10)+(r+k-r)+s by ring]
  unfold all around direct across
  apply Piece.keep
  apply Piece.keep
  apply Piece.keep
  exact Piece.later _ _ _ a

end EastRoof
end TriAPX.Patch
