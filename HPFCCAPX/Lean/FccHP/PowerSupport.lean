module

public import FccHP.PowerQuery

/-! No counted contribution survives a passing endpoint comparison. -/
@[expose] public section
namespace FccHP.Power
open Expander Mix
variable {X I A : Type} {n a b t : ℕ}

variable (P : Equiv.Perm (X × I)) (R : X → Report I A t)

variable (C : Rule X I A)

theorem left_vote (rev : Function.Involutive P) (w : Full X I t) (a : Fin t) :
    vote P R (port P w (stepAt a)).1 a (outward P w a.val (by omega)).2 =
      R w.1 a (piece w 0 a.val (by omega)) := by
  have h : (port P w (stepAt a)).1 = (outward P w a.val (by omega)).1 :=
    (initial P w (stepAt a)).symm
  unfold vote
  rw [h]
  simp only [Prod.mk.eta,outward,undo P rev a.val _]

theorem right_vote (w : Full X I t) (a b : Fin t) :
    vote P R (P (port P w (stepAt a))).1 b (after w a b) =
      R (point P w ((whenAt a b).val+1)) b (rightWord P w a b) := by
  unfold vote
  dsimp only
  rw [right_stop P w a b]
  rfl

variable [DecidableEq A] (f : X → A)

theorem uncounted (rev : Function.Involutive P) (w : Full X I t) (a b : Fin t)
    (h : check P C w (R w.1,R (point P w ((whenAt a b).val+1))) a b = 1) :
    contribution P R f (violates P C f) w a b = 0 := by
  unfold contribution weight agrees
  rw [left_vote P R rev w a,right_vote P R w a b]
  split_ifs with left right
  · unfold check at h
    dsimp only at h
    rw [left,right] at h
    have t : (baseGraph P C).holds f (port P w (stepAt a)) := h
    simp [mark,violates,t]
  all_goals simp

def refused (z : Sample X I t) := decide (¬ (powered P C t).holds R z)

theorem support (rev : Function.Involutive P) (z : Sample X I t)
    (h : refused P R C z = false) :
    score P R f (violates P C f) z = 0 := by
  have ok : (powered P C t).holds R z := by simpa [refused] using h
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  split
  · rename_i e
    apply uncounted P R C f rev
    rw [e]
    exact (passes P C R z).mp ok a b e
  rfl

end FccHP.Power
