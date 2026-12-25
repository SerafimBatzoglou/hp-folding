module

public import CubicHP.StackFormEvaluate

/-! A numbered port has exactly the binary digits of its number, in low-bit-first order. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x y z : U → Tape} {d : U → ℕ}

variable {i j : U → ℕ}

open Tower

theorem ground_order (i : ℕ) (a : (ground i).E) :
    groundBits i a = List.ofFn (fun j => finTwoEquiv (labeling i a j)) := by
  have e (s : Tape) : (s.map fun b => [b]).flatten = s := by
    induction s with
    | nil => rfl
    | cons b s ih => rw [List.map_cons,List.flatten_cons,List.singleton_append,ih]
  have t := e (List.ofFn (fun j => finTwoEquiv (labeling i a j)))
  rw [List.map_ofFn] at t
  exact t

def point (i : ℕ) := Witness.points (labeling i)

theorem point_order (i : ℕ) (a : Fin (2^(2^i))) :
    groundBits i (point i a) = List.ofFn (fun j : Fin (2^i) => a.val.testBit j.val) := by
  rw [ground_order]
  apply congrArg List.ofFn
  funext j
  simp only [point,Witness.points,Equiv.trans_apply,Equiv.apply_symm_apply]
  have e := (show ∀ x : Fin 2, finTwoEquiv x = decide (x.val = 1) by decide) (finFunctionFinEquiv.symm a j)
  rw [e,Nat.testBit_eq_decide_div_mod_eq]
  rfl

theorem pointFast {q : ∀ u, Fin (2^(2^i u))}
    (w : Count k x (fun u => 2^i u)) (a : Count k x (fun u => (q u).val)) :
    Fast k x (fun u => groundBits (i u) (point (i u) (q u))) := by
  simp only [point_order]
  apply Coding.vector w
  intro W f z j src idx
  exact Coding.bitAt (src.trans (a.pull f)) idx

end CubicHP.Machine.Stack.BinaryTower
