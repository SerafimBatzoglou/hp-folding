module

public import SquareFold.SitePool

/-! A transferred block can begin at the cut whose first head is
the old Y and whose last is the old X. Shift both old anchors by
one lap so every matched pair lies ahead of them. -/
@[expose] public section
namespace SquareFold.Sites
open SquareFold.Units

structure Transfer (s t : Finset ℤ) (k h : ℤ) (p : ℤ × ℤ) : Prop where
  src : Belongs s t k p
  move : Cuts.boundary (heads s) (reflect (-1) (heads t)) p
  last : asc s t h p.1 + 1 = Cuts.size (heads s) (reflect (-1) (heads t))
  first : asc s t h p.2 = 0

variable {s t : Finset ℤ} {n k h a c x y : ℤ} {P : ℤ → Prop} {p q : ℤ × ℤ}

theorem transfer (f : Frame s t n P) (i : p.1 ∈ heads s)
    (j : p.2 ∈ reflect (-1) (heads t))
    (move : Cuts.boundary (heads s) (reflect (-1) (heads t)) p) :
    Transfer s t (Cuts.label (heads s) (reflect (-1) (heads t)) p)
      (Cuts.destination (heads s) (reflect (-1) (heads t)) p) p := by
  obtain ⟨a,c⟩ := (Cuts.transfer f.apart i j (Cuts.destination_mem f.apart i j)).mp ⟨move,rfl⟩
  exact ⟨⟨i,j,rfl⟩,move,a,c⟩

theorem Frame.lap (f : Frame s t n P) (i : a ∈ heads s) (j : c ∈ heads s)
    (l : Forward n c a (x-y)) : Forward n a c (y-(x-n)) := by
  have := f.width (head_mem i) (head_mem j)
  have := f.width (head_mem j) (head_mem i)
  obtain ⟨_,_,_⟩ := l
  constructor <;> omega

namespace Transfer

theorem ranks (d : Transfer s t k h p) :
    asc s t h p.2 < asc s t h p.1 ∧
      (↑(reflect (-1) (heads t)).card:ℤ) ≤ asc s t h p.1 ∧
      asc s t h p.2 < (reflect (-1) (heads t)).card := by
  have := Finset.card_pos.mpr ⟨_,d.src.hx⟩
  have := Finset.card_pos.mpr ⟨_,d.src.hb⟩
  have := d.first
  have z := d.last
  unfold Cuts.size at z
  omega

theorem length (d : Transfer s t k h p) (f : Frame s t n P) :
    gap (lx s t n h p-n) (ly s t n h p-n) = left s t n k p.2-left s t n k p.1+n := by
  obtain ⟨_,_,_⟩ := d.src.distance f
  obtain ⟨_,_,_⟩ := f.forward d.src.rightMem d.src.leftMem d.ranks.1
  have := actual s t n h p
  unfold gap at *
  omega

theorem ahead (d : Transfer s t k h p) (f : Frame s t n P) (j : Belongs s t h q) :
    Before s t n h q (lifted s t n p.1 (lx s t n h p-n))
      (lifted t s n (-1-p.2) (ly s t n h p-n)) := by
  have i := d.src
  have a : asc s t h q.1 < asc s t h p.1 := (j.fits f).left.2.trans_le d.ranks.2.1
  have c : desc s t h (-1-q.2) < desc s t h (-1-p.2) := by
    rw [← ry_eq,← ry_eq,ry,ry,neg_lt_neg_iff]
    exact d.ranks.2.2.trans_le (j.fits f).right.1
  exact ⟨fun _ u => arrive f i.hx j.hx u (f.lap i.hx j.hx
      ((f.left_order h).go _ j.hx _ i.hx a)),
    fun _ v => arrive f.swap i.hy j.hy v (f.swap.lap i.hy j.hy
      ((f.right_order h).go _ j.hy _ i.hy c))⟩

end Transfer
end SquareFold.Sites
