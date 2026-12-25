module

public import FccHP.PowerBallot

/-! Uniform popularity of the decoded label over the mixture of path lengths. -/
@[expose] public section
namespace FccHP.Power
open Expander Mix
variable {X I A : Type} {n a b t : ℕ}

variable (P : Equiv.Perm (X × I)) (R : X → Report I A t)

variable [DecidableEq A]

def agrees (f : X → A) (x : X) (a : Fin t) (p : Path I a.val) : ℚ :=
  if vote P R x a p = f x then 1 else 0

theorem agrees_pos (f : X → A) (x : X) (a : Fin t) (p : Path I a.val) :
    0 ≤ agrees P R f x a p := by unfold agrees; split <;> norm_num

variable [Fintype I]

def poll (x : X) (i : A) :=
  ∑ a : Fin t, avg (fun p => if vote P R x a p = i then (1:ℚ) else 0)

def decode (m : Menu A) (x : X) := m.pick (poll P R x)

def popularity (f : X → A) (x : X) := ∑ a, avg (agrees P R f x a)

theorem popular_nonneg (f : X → A) (x : X) : 0 ≤ popularity P R f x :=
  Finset.sum_nonneg (fun a _ => Finset.expect_nonneg (fun p _ => agrees_pos P R f x a p))

variable [Nonempty I]

theorem poll_total [Fintype A] (x : X) :
    ∑ i, poll P R x i = t := by
  unfold poll
  rw [Finset.sum_comm]
  simp only [sum_avg]
  simp [avg_const]

theorem popular [Fintype A] (m : Menu A) (x : X) :
    (t:ℚ) ≤ Fintype.card A * popularity P R (decode P R m) x := by
  rw [← poll_total P R x]
  exact m.large _

theorem decode_truth (m : Menu A) (rev : Function.Involutive P) (pos : 0 < t) (f : X → A) :
    decode P (truth P f (t := t)) m = f := by
  funext x
  by_contra ne
  have h : poll P (truth P f (t := t)) x (f x) ≤
      poll P (truth P f (t := t)) x (decode P (truth P f (t := t)) m x) := m.wins _ _
  simp [poll,vote_truth P rev,avg_const,Ne.symm ne] at h
  omega

end FccHP.Power
