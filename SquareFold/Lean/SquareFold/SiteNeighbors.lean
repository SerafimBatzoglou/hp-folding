module

public import SquareFold.SiteFiber

/-! The two projections of consecutive pairs really are consecutive
head steps. Even without consecutiveness a later pair excludes an
overlap at the earlier one. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP SquareFold.Units

structure Adjacent (s t : Finset ℤ) (k : ℤ) (p q : ℤ × ℤ) : Prop where
  prev : Belongs s t k p
  curr : Belongs s t k q
  lt : rx s t k p < rx s t k q
  clear : ∀ r, Belongs s t k r → rx s t k p < rx s t k r → rx s t k r < rx s t k q → False

variable {s t : Finset ℤ} {k : ℤ} {p q : ℤ × ℤ} {w : Word} {b : Board w}
  {n : ℤ} {P : ℤ → Prop}

theorem Belongs.follows (i : Belongs s t k p) (j : Belongs s t k q) (f : Frame s t n P)
    (l : rx s t k p < rx s t k q) :
    desc s t k (-1-p.2) < desc s t k (-1-q.2) := by
  rw [← ry_eq,← ry_eq]
  exact (i.nested j f).mp l

theorem Belongs.room (i : Belongs s t k p) (j : Belongs s t k q)
    (f : Frame s t b.n b.hit) (l : rx s t k p < rx s t k q) :
    ¬ overlap s t p.1 (-1-p.2) := by
  have dx := (f.stride i.hx j.hx ((f.left_order k).go _ i.hx _ j.hx l)).1
  have dy := (f.swap.stride i.hy j.hy
    ((f.right_order k).go _ i.hy _ j.hy (i.follows j f l))).1
  have d := (j.draw f).pos
  apply (i.draw f).clear.mp
  unfold gap lx ly at *
  omega

namespace Adjacent

theorem gapX (a : Adjacent s t k p q) (f : Frame s t n P) :
    ∀ u ∈ heads s, asc s t k p.1 < asc s t k u → asc s t k u < asc s t k q.1 → False := by
  intro u hu l r
  obtain ⟨y,j⟩ := a.curr.beforeX f hu r
  exact a.clear (u,y) j l r

theorem gapY (a : Adjacent s t k p q) (f : Frame s t n P) :
    ∀ v ∈ heads t, desc s t k (-1-p.2) < desc s t k v →
      desc s t k v < desc s t k (-1-q.2) → False := by
  intro v hv l r
  rw [← ry_eq] at l r
  obtain ⟨x,j⟩ := a.curr.beforeY f hv r
  exact a.clear _ j ((a.prev.nested j f).mpr l) ((j.nested a.curr f).mpr r)

theorem enterX (a : Adjacent s t k p q) (f : Frame s t n P) :
    Entry s q.1 (lx s t n k q) (tx s t n k p) 0 := by
  have o := f.left_order k
  exact f.entry a.prev.hx a.curr.hx (o.go _ a.prev.hx _ a.curr.hx a.lt)
    (o.consecutive a.prev.hx a.curr.hx a.lt (a.gapX f))

theorem enterY (a : Adjacent s t k p q) (f : Frame s t n P) :
    Entry t (-1-q.2) (ly s t n k q) (ty s t n k p) 0 := by
  have o := f.right_order k
  have l := a.prev.follows a.curr f a.lt
  exact f.swap.entry a.prev.hy a.curr.hy (o.go _ a.prev.hy _ a.curr.hy l)
    (o.consecutive a.prev.hy a.curr.hy l (a.gapY f))

theorem later (a : Adjacent s t k p q) (f : Frame s t n P) :
    ¬ Cuts.opens (heads s) (reflect (-1) (heads t)) (q.1,-1-(-1-q.2)) :=
  fun h => a.lt.not_ge ((a.curr.opens f).mp h p a.prev)

end Adjacent
end SquareFold.Sites
