module

public import SquareFold.DirectedCode

/-! The two entry lengths in physical order. A lifted advance
differs from the difference of representatives by zero or one period. -/
@[expose] public section
namespace SquareFold.Directed
open SquareHP Alignment Alignment.Match
open Sites (Board)
open Replay (Feed)

def leadL (n : ℤ) (x y : Offer) := Alignment.advance n left x y - extraL x
def leadR (n : ℤ) (x y : Offer) := Alignment.advance n right x y - extraR x

variable {w : Word} {b : Board w} {n D E : ℤ} {x y : Offer} {f : Feed}

structure Letter (n : ℤ) (x y : Offer) (f : Feed) (D E : ℤ) : Prop where
  a : f.a = D :: trailing (extraL y)
  b : f.b = E :: trailing (extraR y)
  l : GapCode D (leadL n x y)
  r : GapCode E (leadR n x y)
  allowed : f ∈ inputs (side x)
  mode : f.mode = side y
  pay : y.charge ≤ f.price

theorem letter (q : Entry n x y) : ∃ f D E, Letter n x y f D E := by
  obtain ⟨D,E,c⟩ := encode q
  have u := c.center
  have v := c.partner
  have a := tails y D E
  cases h : y.centerLeft with
  | false =>
    have e : entryX n x y = leadR n x y ∧ entryY n x y = leadL n x y := by
      cases i : x.centerLeft <;> simp [entryX,entryY,leadL,leadR,extraL,extraR,h,i]
    rw [e.1] at u
    rw [e.2] at v
    refine ⟨_,E,D,⟨?_,?_,v,u,c.allowed,?_,?_⟩⟩
    · rw [← a.1,h]; rfl
    · rw [← a.2,h]; rfl
    · rw [h,side,h]; rfl
    rw [h]
    exact c.pay
  | true =>
    have e : entryX n x y = leadL n x y ∧ entryY n x y = leadR n x y := by
      cases i : x.centerLeft <;> simp [entryX,entryY,leadL,leadR,extraL,extraR,h,i]
    rw [e.1] at u
    rw [e.2] at v
    refine ⟨_,D,E,⟨?_,?_,u,v,c.allowed,?_,?_⟩⟩
    · rw [← a.1,h]; rfl
    · rw [← a.2,h]; rfl
    · rw [h,side,h]; rfl
    rw [h]
    exact c.pay

theorem room_eq (q : nested n x y) :
    inner n x = leadL n x y + leadR n x y + span n y := by
  have := extras x
  unfold nested at q
  unfold inner leadL leadR
  omega

theorem transfer_left (b : Board w) (x y : Offer) (i : ℤ) :
    b.after (lastL x) (leadL b.n x y+i) = b.after (left y) i := by
  unfold Board.after lastL leadL Alignment.advance lap
  split
  · rw [mul_zero,show left x+extraL x+(left y-left x+0-extraL x+i)=left y+i by omega]
  rw [mul_one,show left x+extraL x+(left y-left x+b.n-extraL x+i)=left y+i+b.n by omega]
  exact propext (b.plus _)

theorem transfer_right (q : nested b.n x y) (i : ℤ) :
    b.after (lastL x) (inner b.n x-(leadR b.n x y+i)) = b.hit (-(right y+i)) := by
  rw [show inner b.n x-(leadR b.n x y+i)=leadL b.n x y+(span b.n y-i)
    by rw [room_eq q]; omega,transfer_left,right_hit]

end SquareFold.Directed
