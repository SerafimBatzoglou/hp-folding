module
public import TriAPX.OutwardWall

/-! The unmarked gap Y₂ follows the two western sides and the
bottom of the hexagon to the far row of B. -/
@[expose] public section
namespace TriAPX.Patch

structure FarSide (r k c : ℤ) : Prop where
  wide : c+10 < r
  positive : 0 < c
  high : 10 ≤ k

namespace FarSide
variable {r k c : ℤ} (F : FarSide r k c)

include F in
theorem size : 0 < r := by have := F.wide; have := F.positive; omega

def start := (Piece.vertical 0 (show r ≤ r-1+k by have := F.high; omega)).reverse

def slope : Piece (0,r) (-r,0) r (fun z => -r ≤ z.1 ∧ z.1 ≤ 0 ∧ z.2 = z.1+r) :=
  (Piece.diagonal r (show -r ≤ 0 by have := F.size; omega)).reverse.label
    (by simp) (by simp) (by ring)

def first := F.start.join F.slope (by
  intro z a b
  exact Prod.ext a.1 (by have := a.1; have := b.2.2; omega))

def wall := (Piece.vertical (-r) (show -r ≤ 0 by have := F.size; omega)).reverse

def turn := F.first.join F.wall (by
  intro z a b
  have := F.size
  simp only [Prod.ext_iff]
  rcases a with h|h <;> omega)

def base := Piece.horizontal (-r) (show -r ≤ -(c+10) by have := F.wide; omega)

def bottom := F.turn.join F.base (by
  intro z a b
  have := F.size
  simp only [Prod.ext_iff]
  rcases a with (h|h)|h <;> omega)

def descend := (Piece.vertical (-(c+10)) (show -r-k ≤ -r by have := F.high; omega)).reverse

def lowered := F.bottom.join F.descend (by
  intro z a b
  have := F.wide
  have := F.positive
  simp only [Prod.ext_iff]
  rcases a with ((h|h)|h)|h <;> omega)

def last (r k c : ℤ) := Piece.horizontal (-r-k) (show -(c+10) ≤ -c by omega)

def all := F.lowered.join (last r k c) (by
  intro z a b
  have := F.high
  have := F.size
  simp only [Prod.ext_iff]
  rcases a with (((h|h)|h)|h)|h <;> omega)

theorem length : F.all.path.len = (k-1)+2*r+(r-(c+10))+k+10 := by
  rw [Piece.len]; ring

theorem bounds {z : Site} (m : F.all.path.visits z) :
    (z.1 = 0 ∧ r ≤ z.2 ∧ z.2 ≤ r-1+k) ∨
    (-r ≤ z.1 ∧ z.1 ≤ 0 ∧ z.2 = z.1+r) ∨
    (z.1 = -r ∧ -r ≤ z.2 ∧ z.2 ≤ 0) ∨
    (-r ≤ z.1 ∧ z.1 ≤ -(c+10) ∧ z.2 = -r) ∨
    (z.1 = -(c+10) ∧ -r-k ≤ z.2 ∧ z.2 ≤ -r) ∨
    (-(c+10) ≤ z.1 ∧ z.1 ≤ -c ∧ z.2 = -r-k) := by
  have h := F.all.sites m
  simp only [or_assoc] at h
  exact h

end FarSide
end TriAPX.Patch
