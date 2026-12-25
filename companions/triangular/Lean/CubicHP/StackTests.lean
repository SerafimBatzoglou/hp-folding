module

public import CubicHP.StackOfFn

/-! Serialize and recover all fixed-arity predicate bits and the three addresses of a constraint. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Clause Amplify
variable {U R : Type} {k : U → R} {x : U → Tape}

theorem Fast.vector {m : ℕ} {v : U → Fin m → Bool}
    (h : ∀ j, Fast k x (fun u => [v u j])) :
    Fast k x (fun u => List.ofFn (v u)) := by
  induction m with
  | zero =>
    simpa only [List.ofFn_zero] using Fast.const k x []
  | succ n ih =>
    have t := ih (v := fun u j => v u j.succ) (fun i => h i.succ)
    apply ((h 0).cons t).congr
    intro u
    rw [List.ofFn_succ]

theorem Fast.component {m : ℕ} {v : U → Fin m → Bool}
    (h : Fast k x (fun u => List.ofFn (v u))) (j : Fin m) :
    Fast k x (fun u => [v u j]) := by
  apply ((h.discard (.const _ _ j.val)).inspect (fun o => o.getD false)).congr
  intro u
  simp [List.head?_drop]

def patternBits {d : ℕ} (p : Assignment d → Bool) :=
  List.ofFn (fun j => p (finFunctionFinEquiv.symm j))

theorem Fast.patterns {d : ℕ} {p : U → Assignment d → Bool}
    (h : ∀ a, Fast k x (fun u => [p u a])) : Fast k x (fun u => patternBits (p u)) :=
  Fast.vector (v := fun u j => p u (finFunctionFinEquiv.symm j)) (fun _ => h _)

theorem Fast.pattern {d : ℕ} {p : U → Assignment d → Bool}
    (h : Fast k x (fun u => patternBits (p u))) (a : Assignment d) :
    Fast k x (fun u => [p u a]) := by
  apply (Fast.component (v := fun u j => p u (finFunctionFinEquiv.symm j)) h
    (finFunctionFinEquiv a)).congr
  intro u
  simp

def testBits (p : Problem) (j : Fin p.rows) :=
  let f := p.data.address j
  pairBits (unary (f 0).val) (pairBits (unary (f 1).val)
    (pairBits (unary (f 2).val) (patternBits (p.data.accepts j))))

variable {p : U → Problem} {j : ∀ u, Fin (p u).rows}

theorem Fast.testBits (a : ∀ d, Count k x (fun u => ((p u).data.address (j u) d).val))
    (b : ∀ z, Fast k x (fun u => [(p u).data.accepts (j u) z])) :
    Fast k x (fun u => Stack.testBits (p u) (j u)) :=
  Fast.pair (a 0) (Fast.pair (a 1) (Fast.pair (a 2)
    (Fast.patterns (p := fun u => (p u).data.accepts (j u)) b)))

theorem Fast.readTest (h : Fast k x (fun u => Stack.testBits (p u) (j u))) :
    (∀ d, Count k x (fun u => ((p u).data.address (j u) d).val)) ∧
    (∀ z, Fast k x (fun u => [(p u).data.accepts (j u) z])) := by
  refine ⟨?_,Fast.pattern (p := fun u => (p u).data.accepts (j u)) h.second.second.second⟩
  intro d
  fin_cases d
  · exact h.first
  · exact h.second.first
  · exact h.second.second.first

end CubicHP.Machine.Stack
