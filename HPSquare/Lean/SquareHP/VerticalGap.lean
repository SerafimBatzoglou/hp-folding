module

public import SquareHP.Shadows

/-! Pairwise overlap forces a vertical gap. Three gaps suffice for the
    cover exclusions even if the clean columns are different. -/
@[expose] public section
namespace SquareHP.Strip

namespace Section
variable {S T U : Section} {x r s e Z : ℤ} {p q : Site}

def Gap (S T : Section) (e : ℤ) :=
  S.radius+T.radius-e ≤ max (S.y-T.y) (T.y-S.y)

def Inside (S : Section) (Z e : ℤ) :=
  -e ≤ S.y-S.radius ∧ S.y+S.radius ≤ 100*Z+e

theorem Deep.vertical (h : Deep x p r e) (g : Deep x q s e) (pos : 0 ≤ e)
    (sep : r+s-e ≤ supDist p q) : r+s-e ≤ max (p.2-q.2) (q.2-p.2) := by
  unfold Deep at h g
  unfold supDist at sep
  omega

theorem two_height (a : S.Inside Z e) (b : T.Inside Z e) (g : S.Gap T e) :
    2*(S.radius+T.radius) ≤ 100*Z+3*e := by
  unfold Inside at a b
  unfold Gap at g
  omega

theorem three_height (a : S.Inside Z e) (b : T.Inside Z e) (c : U.Inside Z e)
    (g : S.Gap T e) (h : S.Gap U e) (i : T.Gap U e) :
    2*(S.radius+T.radius+U.radius) ≤ 100*Z+4*e := by
  unfold Inside at a b c
  unfold Gap at g h i
  omega

end Section

namespace Packing
variable {ι : Type} {I D : Finset ι} {n : ι → ℕ} {r : ι → ℕ → ℤ}
  {p : ι → ℕ → Site} {v : ι → Site} {Q Z e a : ℤ}
  (G : Packing I D n r p v Q Z e)
  {i k : ι} {S T : Section}

include G

theorem inside (m : i ∈ I) (h : i ∉ D) (c : S.Covered (n i) (r i) (p i)) (w : S.lo < S.hi) :
    S.Inside Z e := by
  obtain ⟨j,b,y,f,_⟩ := c.2 S.lo le_rfl w
  have := G.fits i m h j b
  unfold Fits at this
  unfold Section.Inside
  omega

theorem overlap (m : i ∈ I) (h : i ∉ D) (u : k ∈ I) (w : k ∉ D) (ne : i ≠ k)
    (c : S.Covered (n i) (r i) (p i)) (d : T.Covered (n k) (r k) (p k))
    (pos : 0 ≤ e) (large : 120*e < a) (o : S.Overlap T a) : S.Gap T e := by
  have f := fringes_card (r i) (p i) pos c.1
  have g := fringes_card (r k) (p k) pos d.1
  obtain ⟨x,b,t,l,z,j,k'⟩ := Section.clean_column (U := fringes (n i) (r i) (p i) e)
    (V := fringes (n k) (r k) (p k) e) o (by omega)
  obtain ⟨j1,h1,y1,r1,g1⟩ := c.deep b t j
  obtain ⟨j2,h2,y2,r2,g2⟩ := d.deep l z k'
  have := g1.vertical g2 pos (G.apart i m h k u w ne j1 h1 j2 h2)
  unfold Section.Gap
  omega

end Packing
end SquareHP.Strip
