module

public import CubicHP.WalkCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Decompose independent port coins and change variables by reversing just the prefix. -/
@[expose] public section
namespace CubicHP.PortWalk

open Mix LongCode
variable {A V : Type} {i j n : ℕ}

theorem of_append (p : Tape A i) (q : Tape A j) :
    List.ofFn (Fin.append p q) = List.ofFn p ++ List.ofFn q := by
  rw [List.ofFn_add]
  change (List.ofFn (fun k => Fin.append p q (Fin.castAdd j k))) ++ _ = _
  simp only [Fin.append_left,Fin.append_right]

variable [Fintype A]

theorem avg_append (f : List A → ℚ) :
    (mean fun t : Tape A (i+j) => f (List.ofFn t)) =
      mean fun p : Tape A i => mean fun q : Tape A j => f (List.ofFn p ++ List.ofFn q) := by
  rw [reindex (Fin.appendEquiv i j),mean_pair]
  exact congrArg mean (funext fun p => congrArg mean (funext fun q =>
    congrArg f (of_append p q)))

theorem avg_cons (f : List A → ℚ) :
    (mean fun t : Tape A (n+1) => f (List.ofFn t)) =
      mean fun a : A => mean fun q : Tape A n => f (a::List.ofFn q) := by
  rw [by_first]
  simp only [cons,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]

theorem avg_split (h : i + j < n) (f : List A → ℚ) :
    (mean fun t : Tape A n => f (List.ofFn t)) =
      mean fun p : Tape A i => mean fun a : A => mean fun q : Tape A j =>
        mean fun r : Tape A (n-(i+j+1)) => f (List.ofFn p ++ a::(List.ofFn q ++ List.ofFn r)) := by
  generalize hz : n-(i+j+1) = z
  have e : n = i + ((j+z)+1) := by omega
  conv_lhs => rw [e]
  rw [avg_append]
  congr 1
  funext p
  rw [avg_cons (fun l => f (List.ofFn p ++ l))]
  congr 1
  funext a
  exact avg_append (fun l => f (List.ofFn p ++ a::l))

namespace Graph
variable [Fintype V] (G : Graph V A)

theorem reverse_prefix (f : V → List A → ℚ) :
    (mean fun v => mean fun t : Tape A i => f (G.run v (List.ofFn t)).1
      (G.run v (List.ofFn t)).2) =
    mean fun v => mean fun t : Tape A i => f v (List.ofFn t) := by
  have e (v : V) (t : Tape A i) : f (G.traverse i (v,t)).1 (List.ofFn (G.traverse i (v,t)).2) =
      f (G.run v (List.ofFn t)).1 (G.run v (List.ofFn t)).2 :=
    congrArg (fun w => f w.1 w.2) (G.traverse_eq (v,t))
  have z := mean_perm (G.perm i) (fun w => f w.1 (List.ofFn w.2))
  rw [mean_pair,mean_pair (fun w => f w.1 (List.ofFn w.2))] at z
  simp only [perm,Equiv.coe_fn_mk,e] at z
  exact z

end Graph

end CubicHP.PortWalk
