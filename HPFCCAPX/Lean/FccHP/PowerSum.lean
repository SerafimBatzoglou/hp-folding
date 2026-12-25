module

public import FccHP.PowerTrace
public import Mathlib.Algebra.BigOperators.Fin

/-! Index the actual traversal count by time, including repeated traversals. -/
@[expose] public section
namespace FccHP.Power
open Expander Mix
variable {X I A : Type} {n a b t : ℕ}

variable (P : Equiv.Perm (X × I))

def drop (w : Walk X I (n+1)) : Walk X I n :=
  ((P (w.1,w.2 0)).1,fun j => w.2 j.succ)

theorem drop_point (w : Walk X I (n+1)) (j : ℕ) (h : j ≤ n) :
    point P (drop P w) j = point P w (j+1) := by
  induction j with
  | zero => rw [point,point,dite_eq_left (by omega)]; rfl
  | succ j ih =>
    rw [show point P (drop P w) (j+1) = (P (port P (drop P w) ⟨j,by omega⟩)).1 from
      advance P (drop P w) ⟨j,by omega⟩]
    unfold port
    dsimp only
    rw [ih (by omega)]
    exact (advance P w ⟨j+1,by omega⟩).symm

theorem drop_port (w : Walk X I (n+1)) (j : Fin n) :
    port P (drop P w) j = port P w j.succ := by
  unfold port
  rw [drop_point P w _ j.isLt.le]
  rfl

theorem hits_sum (B : X × I → ℚ) (w : Walk X I n) :
    hits P B n w.1 w.2 = ∑ j : Fin n, B (port P w j) := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    rw [hits,Fin.sum_univ_succ]
    have h := ih (drop P w)
    simp only [drop_port] at h
    exact congrArg (B (w.1,w.2 0) + ·) h

end FccHP.Power
