module

public import SquareFold.SiteSpan

/-! Positions strictly between two ranks are represented. If no
such rank exists, the second head is the first possible head of
its color in the clockwise physical order. -/
@[expose] public section
namespace SquareFold.Sites
open SquareFold.Units

variable {A B s t : Finset ℤ} {k n a c u v z x y : ℤ} {P : ℤ → Prop} {p : ℤ × ℤ}

theorem pos_range (d : Disjoint A B) (h : k ∈ Cuts.cuts A B) :
    (A ∪ B).image (Cuts.pos A B k) = Cuts.cuts A B := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_Ico.mpr (Cuts.pos_bound h hx)
  rw [Finset.card_image_of_injOn,Finset.card_union_of_disjoint d,Cuts.cuts_card]
  intro i hi j hj e
  exact Cuts.pos_inj hi hj e

theorem head_carrier (h : z ∈ carrier (heads s) (heads t)) : z ∈ carrier s t := by
  rw [carrier_iff] at h ⊢
  exact h.imp head_mem head_mem

theorem Frame.forward (f : Frame s t n P) (i : a ∈ carrier (heads s) (heads t))
    (j : c ∈ carrier (heads s) (heads t)) (l : asc s t k a < asc s t k c) :
    Forward n a c (left s t n k c-left s t n k a) := by
  have := f.spread _ (head_carrier i) _ (head_carrier j)
  have := f.spread _ (head_carrier j) _ (head_carrier i)
  obtain ⟨lo,h,hi⟩ := axis_less (n := n) i j (by omega) l
  exact ⟨sub_pos.mpr lo,hi,h⟩

namespace Belongs

theorem leftMem (i : Belongs s t k p) : p.1 ∈ carrier (heads s) (heads t) :=
  Finset.mem_union_left _ i.hx

theorem rightMem (i : Belongs s t k p) : p.2 ∈ carrier (heads s) (heads t) :=
  Finset.mem_union_right _ i.hb

theorem distance (i : Belongs s t k p) (f : Frame s t n P) :
    Forward n p.1 p.2 (left s t n k p.2-left s t n k p.1) :=
  f.forward i.leftMem i.rightMem ((i.fits f).left.2.trans_le (i.fits f).right.1)

theorem middle (i : Belongs s t k p) (f : Frame s t n P)
    (keep : ¬ Cuts.boundary (heads s) (reflect (-1) (heads t)) p) :
    ∃ z ∈ carrier (heads s) (heads t),
      asc s t k p.1 < asc s t k z ∧ asc s t k z < asc s t k p.2 := by
  have h := i.fits f
  have clear : asc s t k p.1 + 1 < asc s t k p.2 := by
    unfold Cuts.boundary at keep
    simp only [i.eq] at keep
    have := h.left
    have := h.right
    unfold asc
    omega
  have q : asc s t k p.1+1 ∈ Cuts.cuts (heads s) (reflect (-1) (heads t)) :=
    Finset.mem_Ico.mpr ⟨by have := h.left; unfold asc; omega,clear.trans h.right.2⟩
  rw [← pos_range f.apart h.valid] at q
  obtain ⟨z,hz,e⟩ := Finset.mem_image.mp q
  refine ⟨z,hz,?_⟩
  change asc s t k z = _ at e
  omega

theorem immediate (i : Belongs s t k p) (f : Frame s t n P)
    (move : Cuts.boundary (heads s) (reflect (-1) (heads t)) p)
    (j : c ∈ heads t) (q : Span n p.1 c u) :
    left s t n k p.2-left s t n k p.1 ≤ u := by
  have near : asc s t k p.1+1 = asc s t k p.2 := by
    unfold Cuts.boundary at move
    simp only [i.eq] at move
    unfold asc
    omega
  have m : -1-c ∈ carrier (heads s) (heads t) := Finset.mem_union_right _ (Frame.mem_right j)
  have g := i.distance f
  have h := q.hop
  have := q.pos
  unfold gap at h
  rcases lt_trichotomy (asc s t k (-1-c)) (asc s t k p.1) with l|e|l
  · obtain ⟨_,_,_⟩ := f.forward m i.leftMem l
    have v := (f.forward m i.rightMem (show asc s t k (-1-c) < asc s t k p.2 by omega)).bound
    omega
  · have := Cuts.pos_inj m i.leftMem e
    have := q.far
    omega
  rcases eq_or_lt_of_le (show asc s t k p.2 ≤ asc s t k (-1-c) by omega) with e|l
  · have := Cuts.pos_inj i.rightMem m e
    obtain ⟨_,_,_⟩ := g
    omega
  have := (f.forward i.rightMem m l).pos
  obtain ⟨_,_,_⟩ := f.forward i.leftMem m (by omega)
  omega

end Belongs
end SquareFold.Sites
