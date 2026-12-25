module
public import TriAPX.WallPages

/-! An increasing partial match of the synchronization string to
itself, extracted from the scan with the two readings of the insert. -/
@[expose] public section
namespace TriAPX.Wall.Fits
open Finset
variable {w : Word} {f : Fold w} {D : RoofData f} {W : Wall w} {E R : ℤ}
  {i j k l : ℕ} {a b : Edge w} {s : ℕ}
  (h : W.Fits D E R) (cap : Isolated w) (tail : Tailed w s)
  (low : D.pair.onReturn D.patch.2)
include h cap tail low

theorem no_inversion (hi : i < W.n) (hj : j < W.n) (hk : k < W.n) (hl : l < W.n)
    (m : a ∈ W.links f i j) (n : b ∈ W.links f k l) (ik : i < k) (lj : l < j) : False := by
  obtain ⟨u,x,y,_⟩ := W.link_info m
  obtain ⟨v,p,q,_⟩ := W.link_info n
  have a₁ := (mem_filter.mp x).1
  have b₁ := (mem_filter.mp p).1
  have a₂ := (mem_filter.mp y).1
  have b₂ := (mem_filter.mp q).1
  have outside := index_order cap a₁ b₁ (by
    rw [(mem_filter.mp x).2,(mem_filter.mp p).2]; exact W.rising _ hi _ hk ik)
  have inside := index_order cap a₂ b₂ (by
    rw [(mem_filter.mp y).2,(mem_filter.mp q).2]; exact W.falling _ hl _ hj lj)
  have alt : Alternates Fin.val a b := by
    by_cases front : W.front = true
    · have cross := (h.order hk hj p y).1 front
      simp only [outerEnd,innerEnd,front,ite_true] at outside inside cross
      exact ⟨outside,cross,inside⟩
    have cross := (h.order hi hl x q).2 (by simpa using front)
    simp only [outerEnd,innerEnd,ite_eq_right front] at outside inside cross
    exact ⟨inside,cross,outside⟩
  exact f.two_pages tail (f.scanned u).1 (f.scanned v).1 alt (h.same tail low hi hj hk hl m n)

theorem alignment : Alignment (Code.labels W.base W.n) W.n (W.pairs f) where
  size e he := by
    obtain ⟨hi,hj,_⟩ := W.paired.mp he
    exact ⟨hi,hj⟩
  equal e he := by
    obtain ⟨hi,hj,a,m⟩ := W.paired.mp he
    have eq := (W.link_info m).2.2.2.2
    rw [W.label _ hi,W.duplicate _ hj] at eq
    omega
  strict e he d hd ne := by
    obtain ⟨hi,hj,a,m⟩ := W.paired.mp he
    obtain ⟨hk,hl,b,n⟩ := W.paired.mp hd
    have diff := unequal hi hj hk hl m n ne
    have p := h.no_inversion cap tail low hi hj hk hl m n
    have r := h.no_inversion cap tail low hk hl hi hj n m
    rcases lt_or_gt_of_ne diff.1 with lt|lt
    · exact .inl ⟨lt,lt_of_le_of_ne (le_of_not_gt (p lt)) diff.2⟩
    exact .inr ⟨lt,lt_of_le_of_ne (le_of_not_gt (r lt)) diff.2.symm⟩

theorem accuracy : 3*(holes W.n (W.pairs f)).card ≤ 4*(W.n - (W.pairs f).card) :=
  Code.label_accuracy (h.alignment cap tail low)

end TriAPX.Wall.Fits
