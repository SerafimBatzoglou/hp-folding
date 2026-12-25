module

public import SquareFold.SiteOrder

/-! Recover a chronological order of the matched pairs of any cut.
Both projections exhaust the relevant parts of the two arms. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP SquareFold.Units

def fiber (s t : Finset ℤ) (k : ℤ) :=
  (heads s ×ˢ reflect (-1) (heads t)).filter
    (fun p => Cuts.label (heads s) (reflect (-1) (heads t)) p = k)

def rx (s t : Finset ℤ) (k : ℤ) (p : ℤ × ℤ) := asc s t k p.1
def ry (s t : Finset ℤ) (k : ℤ) (p : ℤ × ℤ) := -asc s t k p.2
def lx (s t : Finset ℤ) (n k : ℤ) (p : ℤ × ℤ) := left s t n k p.1
def ly (s t : Finset ℤ) (n k : ℤ) (p : ℤ × ℤ) := right s t n k (-1-p.2)
def tx (s t : Finset ℤ) (n k : ℤ) (p : ℤ × ℤ) := lx s t n k p + extra s p.1
def ty (s t : Finset ℤ) (n k : ℤ) (p : ℤ × ℤ) := ly s t n k p + extra t (-1-p.2)
def price (m : Bool) (s t : Finset ℤ) (p : ℤ × ℤ) := Replay.assigned m s t p.1 (-1-p.2)

structure Belongs (s t : Finset ℤ) (k : ℤ) (p : ℤ × ℤ) : Prop where
  hx : p.1 ∈ heads s
  hb : p.2 ∈ reflect (-1) (heads t)
  eq : Cuts.label (heads s) (reflect (-1) (heads t)) p = k

variable {s t : Finset ℤ} {k : ℤ} {p q : ℤ × ℤ} {w : Word} {b : Board w}
  {n : ℤ} {P : ℤ → Prop}

theorem mem_fiber : p ∈ fiber s t k ↔ Belongs s t k p := by
  simp only [fiber,Finset.mem_filter,Finset.mem_product]
  exact ⟨fun ⟨⟨i,j⟩,e⟩ => ⟨i,j,e⟩,fun h => ⟨⟨h.hx,h.hb⟩,h.eq⟩⟩

theorem ry_eq : ry s t k p = desc s t k (-1-p.2) := by
  simp only [ry,desc,sub_sub_cancel]

namespace Belongs

theorem hy (i : Belongs s t k p) : -1-p.2 ∈ heads t := reflected.mp i.hb

theorem fits (i : Belongs s t k p) (f : Frame s t n P) :
    Cuts.Fits (heads s) (reflect (-1) (heads t)) k p.1 p.2 := by
  rw [← i.eq]
  exact Cuts.fits f.apart i.hx i.hb

theorem draw (i : Belongs s t k p) (f : Frame s t b.n b.hit) :
    Match b s t p.1 (-1-p.2) (lx s t b.n k p) (ly s t b.n k p) := by
  apply f.matched i.hx i.hy
  rw [sub_sub_cancel]
  exact i.eq

theorem nested (i : Belongs s t k p) (j : Belongs s t k q) (f : Frame s t n P) :
    rx s t k p < rx s t k q ↔ ry s t k p < ry s t k q := by
  rw [ry,ry,neg_lt_neg_iff]
  exact Cuts.nested i.hx j.hx i.hb j.hb (i.fits f) (j.fits f)

theorem inj (i : Belongs s t k p) (j : Belongs s t k q) (f : Frame s t n P)
    (e : rx s t k p = rx s t k q) : p=q := by
  have a := (f.left_order k).inj _ i.hx _ j.hx e
  have g := i.fits f
  rw [a] at g
  exact Prod.ext a (Cuts.uniqueY i.hb j.hb g (j.fits f))

theorem beforeX (i : Belongs s t k p) (f : Frame s t n P) {u : ℤ}
    (h : u ∈ heads s) (l : asc s t k u < rx s t k p) :
    ∃ y, Belongs s t k (u,y) := by
  obtain ⟨y,g,e⟩ := Cuts.coversX f.apart (i.fits f).valid h
    (lt_trans l (i.fits f).left.2)
  exact ⟨_,h,g,e⟩

theorem beforeY (i : Belongs s t k p) (f : Frame s t n P) {v : ℤ}
    (h : v ∈ heads t) (l : desc s t k v < ry s t k p) :
    ∃ x, Belongs s t k (x,-1-v) := by
  obtain ⟨x,g,e⟩ := Cuts.coversY f.apart (i.fits f).valid (Frame.mem_right h)
    (le_trans (i.fits f).right.1 (neg_lt_neg_iff.mp l).le)
  exact ⟨_,g,Frame.mem_right h,e⟩

theorem opens (i : Belongs s t k p) (f : Frame s t n P) :
    Cuts.opens (heads s) (reflect (-1) (heads t)) (p.1,-1-(-1-p.2)) ↔
    ∀ q, Belongs s t k q → rx s t k p ≤ rx s t k q := by
  rw [sub_sub_cancel]
  change Cuts.opens _ _ p ↔ _
  unfold Cuts.opens
  rw [i.eq]
  change (∀ u ∈ heads s, rx s t k p ≤ asc s t k u) ↔ _
  refine ⟨fun h q g => h q.1 g.hx,?_⟩
  intro h u hu
  apply le_of_not_gt
  intro lt
  obtain ⟨y,j⟩ := i.beforeX f hu lt
  exact (not_lt_of_ge (h (u,y) j)) lt

end Belongs
end SquareFold.Sites
