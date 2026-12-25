module

public import SquareFold.DirectedLayout
public import SquareFold.DirectedWinner
public import SquareFold.SiteStart

/-! Match coordinates use x and −y, whereas a drawing measures
both arms from a common left origin. Only the left origin needs
transport after a nested entry. -/
@[expose] public section
namespace SquareFold.Directed
open Sites (Board board physical)
open SquareHP SquareFold.Units Alignment Alignment.Match

def extraL (m : Offer) : ℤ := if m.centerLeft then 0 else width m
def extraR (m : Offer) : ℤ := if m.centerLeft then width m else 0
def lastL (m : Offer) := left m + extraL m

variable {w : Word} {b : Board w} {x y m : Offer} {n : ℤ}

theorem extras (m : Offer) : extraL m + extraR m = width m := by
  unfold extraL extraR
  split <;> omega

structure Marks (b : Board w) (m : Offer) : Prop where
  firstL : b.hit (left m)
  firstR : b.hit (-(right m))
  endL : b.hit (lastL m)
  endR : b.hit (-(right m + extraR m))

theorem site_left {t u : Finset (Idx w)} {a : ℤ} (h : a ∈ X false t) (sub : t ⊆ u) :
    (board false u).hit a := by
  obtain ⟨i,e,rfl⟩ := Finset.mem_image.mp h
  exact physical false (sub e)

theorem site_right {t u : Finset (Idx w)} {a : ℤ} (h : a ∈ X true t) (sub : t ⊆ u) :
    (board false u).hit (-a) := by
  obtain ⟨i,e,rfl⟩ := Finset.mem_image.mp h
  rw [show -coord true i = coord false i by simp [coord]]
  exact physical false (sub e)

theorem marks_of_origin {A B : Finset (Idx w)} (o : Origin A B m) :
    Marks (board false (A ∪ B)) m := by
  have a : centers A ⊆ A ∪ B := (center_sub A).trans Finset.subset_union_left
  have d : B ⊆ A ∪ B := Finset.subset_union_right
  have c := o.centerSite
  have p := o.partner
  have h := o.head
  cases e : m.centerLeft <;> rw [e] at c h p
  · have l := site_left p d
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [lastL,left,right,extraL,extraR,e,
      Bool.false_eq_true,↓reduceIte,add_zero]
    · exact site_left h d
    · exact site_right c a
    · rwa [front,sub_add_cancel]
    exact site_right c a
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [lastL,left,right,extraL,extraR,e,↓reduceIte,add_zero]
  · exact site_left c a
  · exact site_right h d
  · exact site_left c a
  rw [front,sub_add_cancel]
  exact site_right p d

theorem marks_selected {c : ℕ} (o : Origin (arms w c).1 (arms w c).2 m) :
    Marks (board false (selected w c)) m := by
  have eq : (arms w c).1 ∪ (arms w c).2 = selected w c := by
    unfold arms selected
    dsimp only
    split
    · rfl
    exact Finset.union_comm _ _
  rw [← eq]
  exact marks_of_origin o

theorem right_hit (b : Board w) (m : Offer) (i : ℤ) :
    b.after (left m) (span b.n m-i) = b.hit (-(right m+i)) := by
  unfold Board.after span liftBit
  split
  · rw [mul_zero,show left m + (0-left m-right m-i) = -(right m+i) by omega]
  rw [mul_one,show left m + (b.n-left m-right m-i) = -(right m+i)+b.n by omega]
  exact propext (b.plus _)

theorem Marks.ends (h : Marks b m) :
    b.after (lastL m) 0 ∧ b.after (lastL m) (inner b.n m) := by
  refine ⟨by simpa only [Board.after,add_zero] using h.endL,?_⟩
  have e := h.endR
  rw [← right_hit b m (extraR m)] at e
  unfold Board.after at e ⊢
  have := extras m
  rw [lastL,inner,show left m+extraL m+(span b.n m-width m)=left m+(span b.n m-extraR m) by omega]
  exact e

theorem span_odd (h : Shape b.n m) : span b.n m % 2 = 1 := by
  have := h.odd
  have := b.even
  rw [span_eq]
  unfold width
  split_ifs <;> omega

end SquareFold.Directed
