module

public import CubicHP.TrackTurnEnd

/-! The first two gaps can end strictly at marker two. Then any
remaining zero-charge tail uses ordinary ladders. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

variable {s : Board} {f g : Line} {free : Bool} {a b c d : ℕ} {x : Site}

theorem Draw.agree (p : s.Draw free f) (h : s.OK) (e : ∀ i ≤ s.duration, g i = f i) :
    s.Draw free g := by
  refine ⟨⟨?_,?_⟩,?_,?_,p.score.extend le_rfl e⟩
  · intro i l j r t
    rw [e i l,e j r] at t
    exact p.run.simple i l j r t
  · intro i l
    rw [e i l.le,e _ l]
    exact p.run.step i l
  · intro i l
    rw [e i l.le]
    exact p.zone i l
  intro i l
  rw [e _ (h.le l le_rfl),p.pins i l]

theorem Draw.continuePlain (p : (s.upto 2).Draw false f) (h : s.OK) (l : 2 ≤ s.width)
    (z : (s.tail 2).charge = 0) : s.Draw free (s.finish f false) := by
  have v : (s.upto 2).Draw false (s.finish f false) :=
    p.agree (h.upto l) (fun _ m => ite_eq_left m)
  rcases l.eq_or_lt with e|e
  · have a : s.upto 2 = s := by rw [e]; rfl
    rw [a] at v
    refine ⟨v.run,?_,v.pins,v.score⟩
    intro i m
    obtain ⟨r,u,b,t⟩ := v.zone i m
    exact ⟨r,u,b,.inl (t.resolve_right fun j => Bool.false_ne_true j.1)⟩
  have q : (s.tail 2).OK := h.part e.le le_rfl
  have t := q.plain z free
  have eq : ∀ j ≤ s.time s.width - s.time 2,
      s.finish f false (s.time 2+j) = move 2 ((s.tail 2).plain j) := by
    intro j _
    by_cases m : j = 0
    · have r := t.pins 0 (Nat.zero_le _)
      rw [q.first] at r
      rw [m,Nat.add_zero,r,move_diag,Nat.add_zero]
      exact v.pins 2 le_rfl
    change s.splice 2 f (s.tail 2).plain _ = _
    rw [Board.splice,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  exact v.append h e le_rfl t eq

structure ResetTwo (s : Board) (d : ℕ) : Prop where
  room : 2 ≤ s.width
  mid : s.time 1 = d
  reset : s.time 2 = d+2
  zero : (s.tail 2).charge = 0

theorem Turn.paid (u : Turn f b c d x) (h : s.OK) (r : s.ResetTwo d)
    (w : Wins (extendTurn f b c d) (d+2) s.H s.charge) :
    s.Draw free (s.finish (extendTurn f b c d) false) := by
  apply Draw.continuePlain _ h r.room r.zero
  have len : (s.upto 2).duration = d+2 := r.reset
  constructor
  · rw [len]; exact u.arc.run
  · rw [len]; exact fun _ => u.zone false
  · intro i l
    change i ≤ 2 at l
    change extendTurn _ _ _ _ (s.time i) = _
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · rw [h.first]; exact u.arc.start
    · rw [r.mid]; exact u.mid
    rw [r.reset]; exact u.arc.stop
  rw [len]
  obtain ⟨E,v,t⟩ := w
  exact ⟨E,le_trans (h.mono r.room le_rfl) v,t⟩

end CubicHP.Ratio.Slide.Board
