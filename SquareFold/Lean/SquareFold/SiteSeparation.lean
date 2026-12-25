module

public import SquareFold.SiteArc

/-! In a non-boundary gap an intervening representative gives room
on one side. The opposite representative of an isolated site then
gives room on the other. At a transferred opening use the full
additional lap instead. -/
@[expose] public section
namespace SquareFold.Sites
open SquareFold.Units

def Safe (n x y : ℤ) := 3 ≤ gap x y ∧ 3 ≤ n-gap x y ∧ gap x y%2=1

variable {s t : Finset ℤ} {k n a c u v z x y : ℤ} {P : ℤ → Prop} {p : ℤ × ℤ}

theorem actual (s t : Finset ℤ) (n k : ℤ) (p : ℤ × ℤ) :
    gap (lx s t n k p) (ly s t n k p) = left s t n k p.2-left s t n k p.1 := by
  simp only [gap,lx,ly,left,right,sub_sub_cancel]
  omega

namespace Belongs

theorem span (i : Belongs s t k p) (f : Frame s t n P) :
    Span n p.1 (-1-p.2) (left s t n k p.2-left s t n k p.1) := by
  obtain ⟨l,h,e⟩ := i.distance f
  exact ⟨l,h,by unfold gap; omega⟩

theorem width (i : Belongs s t k p) (f : Frame s t n P)
    (keep : ¬ Cuts.boundary (heads s) (reflect (-1) (heads t)) p)
    (l : Owned s t p.1 z) (r : Owned t s (-1-p.2) v) :
    3 ≤ left s t n k p.2-left s t n k p.1-travel n p.1 z-travel n (-1-p.2) v := by
  obtain ⟨u,m,h,j⟩ := i.middle f keep
  rcases carrier_iff.mp m with a|a
  · obtain ⟨lo,_,d⟩ := f.forward i.leftMem m h
    have := (f.forward m i.rightMem j).pos
    have := (l.before f i.hx a lo d).1
    exact (i.span f).interior f i.hx i.hy l r (by omega)
  obtain ⟨lo,_,d⟩ := f.forward m i.rightMem j
  have := (f.forward i.leftMem m h).pos
  have := (r.before f.swap i.hy a lo (by omega)).1
  have := (i.span f).symm.interior f.swap i.hy i.hx r l (by omega)
  omega

theorem parity (i : Belongs s t k p) (f : Frame s t n P)
    (l : Owned s t p.1 z) (r : Owned t s (-1-p.2) v) :
    (left s t n k p.2-left s t n k p.1-travel n p.1 z-travel n (-1-p.2) v)%2=1 := by
  have := (i.span f).hop
  have := f.opposite (head_mem i.hx) (head_mem i.hy)
  have := (l.distance f i.hx).2.2
  have := (r.distance f.swap i.hy).2.2
  have := f.even
  omega

theorem retained (i : Belongs s t k p) (f : Frame s t n P)
    (keep : ¬ Cuts.boundary (heads s) (reflect (-1) (heads t)) p)
    (l : Owned s t p.1 z) (r : Owned t s (-1-p.2) v) :
    Safe n (lx s t n k p + travel n p.1 z) (ly s t n k p + travel n (-1-p.2) v) := by
  have := actual s t n k p
  have := i.width f keep l r
  have := i.parity f l r
  have := (i.span f).far
  have := (l.distance f i.hx).1
  have := (r.distance f.swap i.hy).1
  unfold Safe gap at *
  exact ⟨by omega,by omega,by omega⟩

theorem moved (i : Belongs s t k p) (f : Frame s t n P)
    (move : Cuts.boundary (heads s) (reflect (-1) (heads t)) p)
    (l : Owned s t p.1 z) (r : Owned t s (-1-p.2) v)
    (eq : gap x y = left s t n k p.2-left s t n k p.1+n) :
    Safe n (x + travel n p.1 z) (y + travel n (-1-p.2) v) := by
  have := (i.span f).exterior f i.hx i.hy l r (fun _ j _ q => i.immediate f move j q)
  have := i.parity f l r
  have := f.even
  unfold Safe gap at *
  exact ⟨by omega,by omega,by omega⟩

end Belongs
end SquareFold.Sites
