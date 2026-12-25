module

public import CubicHP.SymmetricPorts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Use an independent always-accepting move with probability one half. Preserve reversibility and prove contraction. -/
@[expose] public section
namespace CubicHP.Normalize

open Mix LongCode PortWalk
variable {V A B I : Type} (S : PortWalk.System V A B) (M : Moves V I)
abbrev Combined (A I : Type) := Bool × A × I × I

def randomize : V × Combined A I → V × Combined A I
  | (v,true,a,i,j) => ((S.graph.turn (v,a)).1,true,(S.graph.turn (v,a)).2,i,j)
  | (v,false,a,i,j) => ((M j).symm (M i v),false,a,j,i)

theorem randomized : Function.Involutive (randomize S M) := by
  rintro ⟨v,_|_,a,i,j⟩ <;> simp [randomize,S.graph.twice]

def mixed : PortWalk.System V (Combined A I) B where
  graph := ⟨(randomized S M).toPerm _,randomized S M⟩
  rel e := if e.2.1 then S.rel (e.1,e.2.2.1) else fun _ => 1
  reverse := by
    rintro ⟨v,_|_,a,i,j⟩ x y <;>
      simp [Function.Involutive.toPerm,randomize,S.reverse]

theorem mix_valid (x : V → B) (h : S.base.Valid x) : (mixed S M).base.Valid x := by
  rintro ⟨v,_|_,a,i,j⟩
  · rfl
  · exact h (v,a)

variable [Fintype A] [Fintype I] [Nonempty A] [Nonempty I]
theorem transition (f : V → ℚ) (v : V) :
    (mixed S M).graph.step f v =
      (S.graph.step f v + walk M (walk (fun j => (M j).symm) f) v)/2 := by
  unfold PortWalk.Graph.step
  rw [mean_pair,avg_bool]
  simp only [PortWalk.Graph.next,mixed,Function.Involutive.toPerm,Equiv.coe_fn_mk,
    mean_pair,randomize,mean_const,walk]

variable [Fintype V]
theorem mix_error (x : V → B) : (mixed S M).base.error x = S.base.error x / 2 := by
  have e (v : V) (a : A) (i j : I) :
      (mixed S M).mark x (v,true,a,i,j) = S.mark x (v,a) := rfl
  have z (v : V) (a : A) (i j : I) : (mixed S M).mark x (v,false,a,i,j) = 0 := self _
  change mean ((mixed S M).mark x) = mean (S.mark x) / 2
  simp only [Combined,mean_pair,avg_bool,e,z,mean_const,add_zero,div_eq_mul_inv,avg_right]

variable [Nonempty V]

theorem step_bound (f : V → ℚ) : energy (S.graph.step f) ≤ energy f := by
  have h := mean_mono fun v => mean_sq (fun a => f (S.graph.next v a))
  have eq := S.graph.stationary (fun v => f v ^ 2)
  rw [PortWalk.Graph.energy_avg,PortWalk.Graph.energy_avg f]
  exact mul_le_mul_of_nonneg_left (h.trans_eq eq) (Nat.cast_nonneg _)

theorem mixing (bound : Shrinks M (1/16)) : (mixed S M).graph.Mixing := by
  intro f bal
  let J : Moves V I := fun i => (M i).symm
  have a : energy (walk M (walk J f)) ≤ (1/16)*energy f :=
    (bound _ (remains J bal)).trans (mul_le_mul_of_nonneg_left (contract J f) (by norm_num))
  have z : energy ((mixed S M).graph.step f) ≤
      (energy (S.graph.step f) + energy (walk M (walk J f)))/2 := by
    simp only [energy,transition,← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ => by
      unfold J
      nlinarith [sq_nonneg (S.graph.step f v - walk M (walk (fun j => (M j).symm) f) v)]
  linarith [step_bound S f,nonneg f]

end CubicHP.Normalize
