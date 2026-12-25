module
public import TriAPX.SourceTransfer
public import CubicHP.StackBoundedFamily

/-! Direct recovery from arbitrary ternary systems. The abstract
amplifier interface uses satisfiability in the backwards direction,
but the concrete normalization proof gives contraction without it. -/
@[expose] public section
namespace TriAPX.Source
open CubicHP.Amplify

namespace Reverse
variable {R C : ℕ} (A : Amplifier R C)

def Contracts := ∀ (P : Problem) (y : (A.step P).out.State),
  R*(A.step P).out.errors y < (A.step P).out.rows →
  2*P.errors ((A.step P).back y)*(A.step P).out.rows ≤ (A.step P).out.errors y*P.rows

variable (h : Contracts A)
include h

theorem pass (P : Problem) (y : (A.step P).out.State)
    (few : R*(A.step P).out.errors y < (A.step P).out.rows) :
    R*P.errors ((A.step P).back y) < P.rows := by
  have b := h P y few
  have d : P.errors ((A.step P).back y)*(A.step P).out.rows ≤
      (A.step P).out.errors y*P.rows := (Nat.mul_le_mul_right _ (by omega)).trans b
  apply Nat.lt_of_mul_lt_mul_right (a := (A.step P).out.rows)
  rw [Nat.mul_assoc,Nat.mul_comm P.rows]
  exact ((Nat.mul_le_mul_left _ d).trans_eq
    (Nat.mul_assoc R _ _).symm).trans_lt (Nat.mul_lt_mul_of_pos_right few P.pos)

theorem run (P : Problem) (n : ℕ) (y : (A.run P n).out.State)
    (few : R*(A.run P n).out.errors y < (A.run P n).out.rows) :
    2^n*P.errors ((A.run P n).back y)*(A.run P n).out.rows ≤
      (A.run P n).out.errors y*P.rows := by
  induction n with
  | zero => rw [pow_zero,one_mul]; exact le_rfl
  | succ n ih =>
    let Q := (A.run P n).out
    have m := pass A h Q y few
    rw [Nat.pow_succ]
    exact telescope Q.pos (ih _ m) (h Q y few)

theorem recover (P : Problem) (y : (A.amplify P).out.State)
    (few : R*(A.amplify P).out.errors y < (A.amplify P).out.rows) :
    P.accepts ((A.amplify P).back y) := by
  rw [← Problem.exact_iff]
  let F := A.amplify P
  have g : F.out.errors y < F.out.rows := (Nat.le_mul_of_pos_left _ A.positive).trans_lt few
  have lim : P.rows ≤ 2^Amplifier.rounds P := Nat.le_pow_clog (by decide) P.rows
  have u : 2^Amplifier.rounds P * P.errors (F.back y) * F.out.rows < F.out.rows*P.rows :=
    (run A h P _ y few).trans_lt (Nat.mul_lt_mul_of_pos_right g P.pos)
  rw [Nat.mul_comm F.out.rows] at u
  have low := (Nat.lt_of_mul_lt_mul_right u).trans_le lim
  exact Nat.eq_zero_of_not_pos (fun r => low.not_ge (Nat.le_mul_of_pos_right _ r))

end Reverse

open CubicHP.Normalize

theorem contracts : Reverse.Contracts amplifier := fun P => fixed.contracts P

theorem exactRecovery (P : Problem) (y : (amplifier.amplify P).out.State)
    (few : threshold*(amplifier.amplify P).out.errors y < (amplifier.amplify P).out.rows) :
    P.accepts ((amplifier.amplify P).back y) :=
  Reverse.recover amplifier contracts P y few

theorem amplifyGap (P : Problem) :
    (P.Sat → (amplifier.amplify P).out.Sat) ∧
    (¬P.Sat → ∀ y, (amplifier.amplify P).out.rows ≤
      threshold*(amplifier.amplify P).out.errors y) :=
  ⟨fun yes => amplifier.perfect P yes _,
   fun no y => le_of_not_gt (fun f => no ⟨_,exactRecovery P y f⟩)⟩

end TriAPX.Source
