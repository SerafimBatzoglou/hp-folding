module

public import SquareFold.MixedLayout
public import SquareFold.DirectedHistory

/-! The initial placement needs only the physical span. A singleton
can leave just three steps at the outside, even though the full
directed scan uses stronger bounds on its lifted head. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP Alignment Alignment.Match
open Sites (Board gap)
open Drawing (Chain)
open Drawing.Opening (loss)
open SquareFold.Directed (Marks firstFeed tails tail_chain widths extras extraL extraR lastL
  right_hit tails_start first_ok)
variable {w : Word} {b : Board w} {m : Offer}

def Span (n : ℤ) (m : Offer) : Prop := span n m < n ∧ span n m % 2 = 1

theorem opening (h : Marks b m) (s : Span b.n m) (r : 0 < inner b.n m) :
    Layout b.sites (-loss (outer b.n m)) [firstFeed m] (inner b.n m) (b.after (lastL m)) := by
  let y := -1-left m-span b.n m
  have e : gap (left m) y = span b.n m := by unfold gap y; omega
  have g : gap (left m+extraL m) (y+extraR m) = inner b.n m := by
    have := extras m
    unfold gap at e ⊢
    unfold inner
    omega
  have a : Chain (firstFeed m).a.tail (extraL m) (b.after (left m)) := by
    rw [firstFeed,(tails m 4 4).1]
    exact tail_chain (widths m).1 (by simpa [Board.after] using h.firstL) h.endL
  have c : Chain (firstFeed m).b.tail (extraR m) (fun i => b.right (y+i)) := by
    rw [firstFeed,(tails m 4 4).2]
    have t (i : ℤ) : b.right (y+i) = b.hit (-(right m+i)) := by
      rw [← b.opposite (left m),e,right_hit]
    apply tail_chain (widths m).2
    · rw [t 0,add_zero]
      exact h.firstR
    rw [t]
    exact h.endR
  have q := Sites.initial (f := firstFeed m) (k := 0) a c (g.symm ▸ r)
    (by rw [e]; exact s.1) (by rw [e]; exact s.2) (Or.inl rfl)
  rw [g,e] at q
  simp only [Nat.cast_zero,mul_zero,zero_sub] at q
  exact .first (tails_start q) (first_ok m).1

end SquareFold.Mixed
