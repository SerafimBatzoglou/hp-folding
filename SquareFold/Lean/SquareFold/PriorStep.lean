module

public import SquareFold.PriorEntry

/-! Attach the new strands and return to the old coordinate
system at the tips. This step does not move a subsequent cut. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment Alignment.Match
open SquareFold.Directed (leadL leadR extraL extraR lastL FeedStep transfer_left transfer_right
  strand_of_gap)
open Sites (Board)

variable {w : Word} {b : Board w} {g : Gains} {x y : Offer} {D E v : ℤ}

theorem new_left (b : Board w) (g : Gains) (x y : Offer) (i : ℤ) :
    b.after (lastL x) (stepL b.n g x y+i) = b.hit (firstL g y+i) := by
  rw [stepL,show leadL b.n x y-backL g y+i = leadL b.n x y+(i-backL g y) by omega,
    transfer_left,Board.after,firstL]
  rw [show left y+(i-backL g y)=left y-backL g y+i by omega]

theorem new_right (g : Gains) (q : nested b.n x y) (i : ℤ) :
    b.after (lastL x) (inner b.n x-(stepR b.n g x y+i)) = b.hit (-(firstR g y+i)) := by
  rw [stepR,show leadR b.n x y-backR g y+i = leadR b.n x y+(i-backR g y) by omega,
    transfer_right q,firstR,show right y+(i-backR g y)=right y-backR g y+i by omega]

theorem Code.step (l : Code b.n g x y D E v) (h : Placed b g x) (k : Placed b g y)
    (q : nested b.n x y) (r : 0 < inner b.n y) :
    FeedStep (Directed.side x) (feed g y D E v) (inner b.n x) (leadL b.n x y+extraL y)
      (leadR b.n x y+extraR y) (b.after (lastL x)) := by
  obtain ⟨a,c⟩ := (fields g y D E v).2.2.2
  obtain ⟨u,z⟩ := extent b.n g x y
  refine ⟨by unfold Directed.side; split <;> decide,by rw [a]; simp,by rw [c]; simp,?_,?_,?_⟩
  · rw [a,← u]
    apply strand_of_gap l.physical.1 (widths g y).1 h.marks.ends.1
    · have e := new_left b g x y 0
      rw [add_zero,add_zero] at e
      rw [e]
      exact k.starts.1
    rw [new_left,(endpoints g y).1]
    exact k.marks.endL
  · rw [c,← z]
    apply strand_of_gap l.physical.2 (widths g y).2
    · simpa using h.marks.ends.2
    · have e := new_right g q 0
      rw [add_zero,add_zero] at e
      rw [e]
      exact k.starts.2
    rw [new_right g q,(endpoints g y).2]
    exact k.marks.endR
  rw [Directed.room_eq q]
  have := Directed.extras y
  unfold inner at r
  omega

theorem ready (q : nested b.n x y) :
    inner b.n x-(leadL b.n x y+extraL y)-(leadR b.n x y+extraR y) = inner b.n y ∧
    (fun i => b.after (lastL x) (leadL b.n x y+extraL y+i)) = b.after (lastL y) := by
  constructor
  · rw [Directed.room_eq q,inner]
    have := Directed.extras y
    omega
  funext i
  rw [add_assoc,transfer_left]
  simp only [lastL,Board.after,add_assoc]

end SquareFold.Prior
