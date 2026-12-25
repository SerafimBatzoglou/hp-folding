module

public import CubicHP.TrackUnder

/-! Finish a two-gap prefix that may touch its closing ray.
The free suffix takes an ordinary short first step or follows
a reflected sequence to the eventual reset. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

def finish (s : Board) (f : Line) (rev : Bool) :=
  s.splice 2 f (if rev then (s.tail 2).reversePlain else (s.tail 2).plain)

def subway (s : Board) (t : ℕ) (rev : Bool) :=
  s.finish (under (s.time 1) (s.time 1+t) (s.time 2)) rev

structure Exit (s : Board) (free rev : Bool) : Prop where
  room : 2 < s.width
  zero : (s.tail 2).charge = 0
  reset : if rev then s.ResetEnd free else s.time 3 = s.time 2 + 2

structure Below (s : Board) (t : ℕ) : Prop where
  walk : Under (s.time 1) (s.time 1+t) (s.time 2)
  first : s.H (s.time 1)
  corner : s.H (s.time 1+t)
  second : s.H (s.time 2)
  cap : s.charge ≤ 2

variable {s : Board} {t : ℕ} {free rev : Bool} {f : Line}

theorem OK.reverse_leaves (h : s.OK) : s.Leaves s.reversePlain := by
  intro i l r
  have v := (h.back.plain rfl false).zone (s.duration-i)
    (by rw [h.back_length]; omega)
  have m := v.high.resolve_right fun e => Bool.false_ne_true e.1
  change X (s.back.plain (s.duration-i)) + Y (s.back.plain (s.duration-i)) <
    2*(s.width:ℤ) at m
  simp only [reversePlain,reflected,mirror,X,Y,Nat.add_sub_cancel] at m ⊢
  omega

theorem OK.tail_reset (h : s.OK) (b : 2 < s.width) (u : s.ResetEnd free) :
    (s.tail 2).ResetEnd free := by
  rcases u with u|u
  · exact Or.inl u
  right
  rw [tail,part_length s b.le]
  change s.time s.width - s.time 2 = s.time (2+(s.width-2-1)) - s.time 2 + 2
  rw [show 2+(s.width-2-1) = s.width-1 by omega]
  have := h.le (show 2 ≤ s.width-1 by omega) (by omega)
  unfold duration at u
  omega

theorem Exit.finish (e : s.Exit free rev) (h : s.OK) (a : (s.upto 2).Draw true f) :
    s.Draw free (s.finish f rev) := by
  have b := e.room
  have v : (s.tail 2).OK := h.part b.le le_rfl
  have w : 1 ≤ (s.tail 2).width := by change 1 ≤ s.width-2; omega
  have u := e.reset
  unfold Board.finish
  split at u <;> rename_i k
  · rw [ite_eq_left k]
    apply a.splice h b _ v.reverse_leaves
    refine ⟨v.reverse_run,fun _ => v.reverse_slab w (h.tail_reset b u),
      fun _ => v.reverse_pins,?_⟩
    rw [e.zero]; exact Wins.zero _ _ _
  rw [ite_eq_right k]
  have m : (s.tail 2).time 1 = 2 := by
    change s.time 3 - s.time 2 = 2
    omega
  exact a.splice h b (v.plain e.zero _) (fun _ l _ => v.plain_positive w m l)

theorem Below.draw (p : s.Below t) (h : s.OK) (b : 2 ≤ s.width) :
    (s.upto 2).Draw true (under (s.time 1) (s.time 1+t) (s.time 2)) := by
  have u := p.walk
  refine ⟨u.run,fun _ => Under.slab,?_,u.wins p.first p.corner p.second
    (le_trans (h.mono b le_rfl) p.cap)⟩
  intro i l
  change i ≤ 2 at l
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · change under _ _ _ (s.time 0) = _
    rw [h.first,u.origin]
  · exact u.middle
  exact u.last

theorem Below.paid (p : s.Below t) (h : s.OK) (e : s.Exit free rev) :
    s.Draw free (s.subway t rev) := e.finish h (p.draw h e.room.le)

end CubicHP.Ratio.Slide.Board
