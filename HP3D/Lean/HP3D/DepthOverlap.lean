module

public import HP3D.DepthColumn

/-! The exact charge for a height drop is the sum of two truncated differences. The lower-end terms telescope along the row. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


def dropCost (a b : ℕ) := (a-b)+(a-b-1)

structure Post where
  lo : ℕ
  hi : ℕ

namespace Post

def sites (p : Post) (x z : ℤ) := column x z p.lo p.hi
def mass (p : Post) := p.hi-p.lo
def fee (p q : Post) := dropCost p.lo q.lo + dropCost p.hi q.hi
def worth (p q : Post) : ℤ := 3*(p.mass:ℤ)-2-p.fee q

theorem overlap (p q : Post) (x z : ℤ) :
    2*p.hi ≤ links (p.sites x z) (q.sites (x+1) z) + 1 + 2*q.lo + p.fee q := by
  have g := horizontal x z p.lo p.hi q.lo q.hi
  simp only [common,Nat.card_Ico,Nat.sub_zero] at g
  unfold fee dropCost
  unfold sites
  omega

theorem lower (p q : Post) (e : p.lo < p.hi) (x z : ℤ) :
    2*(p.worth q+2*(p.lo:ℤ)-2*q.lo) ≤
      (volume (p.sites x z):ℤ)+2*links (p.sites x z) (q.sites (x+1) z) := by
  have y : 2*(p.mass-1) ≤ volume (p.sites x z) := inside ..
  have u := p.overlap q x z
  unfold worth
  unfold mass at *
  omega

theorem mono (p q r : Post) (l : q.lo ≤ r.lo) (h : q.hi ≤ r.hi) :
    p.worth q ≤ p.worth r := by
  unfold worth fee dropCost
  omega

theorem loc {p : Post} {x z : ℤ} {y : Site} (h : y ∈ p.sites x z) :
    (cell y) 0=x ∧ (cell y) 2=z ∧ p.lo ≤ (cell y) 1 ∧ (cell y) 1 < p.hi := by
  obtain ⟨i,g,rfl⟩ := mem_image.mp h
  obtain ⟨l,r⟩ := mem_Ico.mp g
  simp [pointAt,cell_site,l,r]

end Post

end HP3D.Profile.Runs.Depth
