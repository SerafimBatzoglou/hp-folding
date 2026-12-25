module

public import CubicHP.SelectMachine

/-! One gate polynomial for all indices, thresholds and seed values of the same source problem. -/
@[expose] public section
namespace CubicHP.Machine.Hardware

open BinarySource Sim Wires Clause
variable {T : Task} {n : ℕ} (H : Hardware T) (x : T.Input)

def perValue (n : ℕ) :=
  (H.scoreTime x n+1)*H.second.layerCost (H.width x n+H.scoreTime x n)
def perTest (n : ℕ) :=
  (H.testTime x n+1)*H.first.layerCost (0+H.testTime x n)
def perLength (n : ℕ) :=
  1+(4+H.width x n*(H.perValue x n+1))+H.perTest x n

theorem branch_cost (num den a : ℕ) (j : Fin (n+1)) :
    (H.branch x num den a j).cost ≤ H.perLength x n :=
  Nat.add_le_add
    (Nat.add_le_add_left (Device.test_cost _ _ _ _ _ _ _ _ (fun i _ =>
      H.second.bit_cost (start n) (tape (T.enc x) j) _ _ i)) 1)
    (H.first.yes_cost (start n) (tape (T.enc x) j) _)

theorem bound (seed : Candidate) (n u v i : ℕ) :
    (H.circuit x seed n u v i).gates ≤ H.perLength x n + (n+1)*(H.perLength x n+3) := by
  unfold circuit
  rw [(Device.spec _ _ (fun _ => 0)).2]
  refine (Device.choose_cost _ _ _ _ (fun _ => rfl) (H.branch_cost x _ _ _)).trans ?_
  rw [List.length_finRange]
  exact Nat.add_le_add_right (H.branch_cost x _ _ _ _) _

open Polynomial
noncomputable def layer (s k : ℕ) (t : Polynomial ℕ) : Polynomial ℕ :=
  (C s + (2*t+1)*3) * C (1+k*4)

noncomputable def budget (p : Polynomial ℕ) :=
  let len := 2*X + 1 + p
  let a := H.test.time.comp len
  let b := H.score.time.comp len
  let w := len + b
  let q := (b+1)*layer H.second.states.length H.second.keys.length (w+b)
  let c := (a+1)*layer H.first.states.length H.first.keys.length (0+a)
  let f := 1 + (4 + w*(q+1)) + c
  f+(p+1)*(f+3)

theorem gates (p : Polynomial ℕ) (seed : Candidate) (u v i : ℕ) :
    (H.circuit x seed (p.eval x.val.length) u v i).gates ≤ (H.budget p).eval x.val.length := by
  simp only [budget,layer,eval_add,eval_mul,eval_C,eval_X,eval_comp,eval_one,eval_zero,eval_ofNat]
  exact H.bound x seed _ u v i

end CubicHP.Machine.Hardware
