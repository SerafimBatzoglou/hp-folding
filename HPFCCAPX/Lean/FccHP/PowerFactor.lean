module

public import FccHP.PowerDomination

/-! Exact first-moment identity after summing over the two lengths. No mixing is used. -/
@[expose] public section
namespace FccHP.Power
open Expander Mix
variable {X I A : Type} {n a b t : ℕ}

variable (P : Equiv.Perm (X × I)) (R : X → Report I A t)

variable [DecidableEq A] (f : X → A) (u : X × I → Bool)

variable [Fintype X] [Fintype I] [Nonempty I]

theorem avg_right {U : Type} [Fintype U] (c : ℚ) (g : U → ℚ) :
    avg (fun i => g i * c) = avg g * c := (Finset.expect_mul _ _ _).symm

theorem fixed_length (rev : Function.Involutive P) (a b : Fin t) :
    avg (fun w => contribution P R f u w a b) =
    avg (fun e => mark u e * avg (agrees P R f e.1 a) * avg (agrees P R f (P e).1 b)) := by
  apply (cut_avg P rev (n := 2*t) (by omega : a.val+1+b.val ≤ 2*t)
    (weight P R f u a b)).trans
  apply congrArg avg
  funext e
  have g (p : Path I a.val) : avg (weight P R f u a b e p) =
      mark u e * agrees P R f e.1 a p * avg (agrees P R f (P e).1 b) := avg_scale _ _
  simp only [g,avg_right,avg_scale]

omit [Nonempty I] in
theorem aggregate :
    (∑ a : Fin t, ∑ b : Fin t,
      avg (fun e => mark u e * avg (agrees P R f e.1 a) * avg (agrees P R f (P e).1 b))) =
    avg (fun e => mark u e * popularity P R f e.1 * popularity P R f (P e).1) := by
  simp only [sum_avg]
  apply congrArg avg
  funext e
  unfold popularity
  rw [Finset.mul_sum _ _ (mark u e),Finset.sum_mul]
  simp only [Finset.mul_sum]

omit [Fintype X] [Fintype I] [Nonempty I] in
theorem sum_lengths (w : Full X I t) :
    ∑ h, score P R f u (w,h) = ∑ a, ∑ b, contribution P R f u w a b := by
  unfold score
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp

theorem identity (rev : Function.Involutive P) :
    (Fintype.card (Length t):ℚ)*avg (score P R f u) =
    avg (fun e => mark u e * popularity P R f e.1 * popularity P R f (P e).1) := by
  rw [avg_prod,← avg_scale]
  have p (w : Full X I t) : (Fintype.card (Length t):ℚ) * avg (fun h => score P R f u (w,h)) =
      ∑ a, ∑ b, contribution P R f u w a b :=
    (Fintype.card_mul_expect _).trans (sum_lengths P R f u w)
  simp only [p,avg_sum,fixed_length P R f u rev]
  exact aggregate P R f u

end FccHP.Power
