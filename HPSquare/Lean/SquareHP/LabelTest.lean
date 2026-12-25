module

public import SquareHP.Barriers

/-! The width tests one direction of label mismatch. The height of
    a token end against the well tests the other, on either side. -/
@[expose] public section
namespace SquareHP.Strip
namespace Section
variable {s t f : Section} {a : ℤ}

def Within (s t : Section) (a : ℤ) := t.lo-a ≤ s.lo ∧ s.hi ≤ t.hi+a

theorem Within.overlap (b : s.Within t a) (sub : s.lo ≤ f.lo ∧ f.hi ≤ s.hi)
    (width : 3*a ≤ f.hi-f.lo) (pos : 0 ≤ a) : f.Overlap t a := by
  unfold Within at b
  unfold Overlap
  omega

end Section

theorem label_eq {j k L a e : ℤ} (trim : a ≤ L) (tol : e ≤ L)
    (width : 4*j-4*L ≤ 4*k+2*a) (height : k-j ≤ 2*L+3*e)
    (step : j = k ∨ j+100*L ≤ k ∨ k+100*L ≤ j) : j = k := by omega

theorem label_spacing (j k L : ℤ) (pos : 0 < L) :
    j*(100*L) = k*(100*L) ∨ j*(100*L)+100*L ≤ k*(100*L) ∨ k*(100*L)+100*L ≤ j*(100*L) := by
  rcases lt_trichotomy j k with h|h|h
  · have := mul_le_mul_of_nonneg_right (show j+1 ≤ k by omega) (show 0 ≤ 100*L by omega)
    rw [add_mul,one_mul] at this
    exact .inr (.inl this)
  · exact .inl (by rw [h])
  · have := mul_le_mul_of_nonneg_right (show k+1 ≤ j by omega) (show 0 ≤ 100*L by omega)
    rw [add_mul,one_mul] at this
    exact .inr (.inr this)

namespace Packing
variable {ι : Type} {I D : Finset ι} {n : ι → ℕ} {r : ι → ℕ → ℤ}
  {p : ι → ℕ → Site} {v : ι → Site} {Q Z e a : ℤ}
  (G : Packing I D n r p v Q Z e)
  {i k : ι} {s t f : Section}
  (m : i ∈ I) (h : i ∉ D) (u : k ∈ I) (w : k ∉ D) (ne : i ≠ k)
  (c : s.Covered (n i) (r i) (p i)) (d : t.Covered (n k) (r k) (p k))
  (pos : 0 ≤ e) (large : 120*e < a)
include G m h u w ne c d pos large

theorem same_label {x y L : ℤ} {token : Section}
    (frame : f.Frame Z e) (level : t.y = f.y) (b : token.Within t a)
    (sub : token.lo ≤ s.lo ∧ s.hi ≤ token.hi) (width : 3*a ≤ s.hi-s.lo)
    (tokenLen : token.hi-token.lo = 120*Z+4*x-4*L)
    (wellLen : t.hi-t.lo = 120*Z+4*y)
    (tip : 26*Z-x-2*L ≤ 2*s.radius) (well : 30*Z+y ≤ t.radius)
    (trim : a ≤ L) (step : x = y ∨ x+100*L ≤ y ∨ y+100*L ≤ x) : x = y := by
  have g := G.overlap m h u w ne c d pos large (b.overlap sub width (by omega))
  have := g.cost (G.inside m h c (by omega)) frame level
  unfold Section.Within at b
  apply label_eq (a := a) (e := e) trim _ _ _ step <;> omega

theorem triple_exclusion {j : ι} (z : j ∈ I) (jlive : j ∉ D) (ij : i ≠ j) (kj : k ≠ j)
    (q : f.Covered (n j) (r j) (p j)) (small : 7*e < 2*Z)
    (tall : 102*Z ≤ 2*(s.radius+t.radius+f.radius))
    (st : s.Overlap t a) (sf : s.Overlap f a) (tf : t.Overlap f a) : False := by
  have g := G.overlap m h u w ne c d pos large st
  have l := G.overlap m h z jlive ij c q pos large sf
  have b := G.overlap u w z jlive kj d q pos large tf
  unfold Section.Overlap at st sf
  have := Section.three_height (G.inside m h c (by omega)) (G.inside u w d (by omega))
    (G.inside z jlive q (by omega)) g l b
  omega

end Packing
end SquareHP.Strip
