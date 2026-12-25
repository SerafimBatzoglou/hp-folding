module

public import CubicHP.WireLayout

/-! Exact addresses and predicates in every compiled ternary row. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Clause Amplify

variable {n : ℕ}

theorem input (c : Circuit n) (i : Fin n) : slot (c.compile.input i) = slot i := by
  induction c with
  | out j => rfl
  | gate g r ih => exact (ih i.succ).trans (old i)

def port (n : ℕ) (b : Block) (j : ℕ) (i : Fin 3) : ℕ :=
  match b.rows[j]? with
  | some g => ![g.left,g.right,n+j] i
  | none => b.out

def check (b : Block) (j : ℕ) (v : Assignment 3) : Bool :=
  match b.rows[j]? with
  | some g => decide (g.op (v 0) (v 1) = v 2)
  | none => decide (v 0 = 1)

theorem compiled (c : Circuit n) (j : Fin c.compile.problem.rows) :
    (∀ i, slot (c.compile.problem.data.address j i) = port n (lower c) j.val i) ∧
    (∀ v, c.compile.problem.data.accepts j v = check (lower c) j.val v) := by
  induction c with
  | out i =>
    have : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ _ _
    subst j
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  | @gate m g r ih =>
    change Fin (r.compile.problem.rows+1) at j
    cases j using Fin.cases with
    | zero =>
      refine ⟨?_,fun _ => rfl⟩
      intro i
      fin_cases i
      · exact (input r g.left.succ).trans (old _)
      · exact (input r g.right.succ).trans (old _)
      · exact (input r 0).trans (fresh _)
    | succ j =>
      refine ⟨?_,(ih j).2⟩
      intro i
      refine ((ih j).1 i).trans ?_
      simp only [port,lower,front,List.singleton_append,Fin.val_succ,
        List.getElem?_cons_succ,show m+1+j.val = m+j.val.succ by omega]

theorem index {m : ℕ} (i : Fin m) : i.val = m - (slot i + 1) := by
  unfold slot
  omega

end CubicHP.Wires.Layout
