module

public import CubicHP.StackFixedRound

/-! Select a unique numbered position by testing each possible entry. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open Amplify
variable {U R : Type} {k : U → R} {x : U → Tape}
    {V : U → Type}

theorem Count.locate (v : ∀ u, Numbering (V u)) (t : ∀ u, V u)
    [∀ u, DecidableEq (V u)] (a : Count k x (fun u => (v u).n))
    (h : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, V (f w)),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (Games.atIndex (fun w => v (f w)) j) →
      Fast (fun w => k (f w)) z (fun w => [decide (j w = t (f w))])) :
    Count k x (Games.atIndex v t) := by
  let item := fun u (i : Fin (v u).n) => if i = (v u).idx (t u) then unary i.val else []
  have b : Table k x (fun u => List.ofFn (item u)) := by
    apply Table.ofFn a
    intro W f z j src idx
    have c := h W f z (fun w => (v (f w)).idx.symm (j w)) src
      (idx.congr fun _ => by simp [Games.atIndex])
    apply (c.guard idx (.const _ _ [])).congr
    intro w
    simp only [item,decide_eq_true_eq,Equiv.symm_apply_eq]
  apply (Count.len b.joined).congr
  intro u
  rw [List.length_flatten,List.map_ofFn,List.sum_ofFn]
  rw [Finset.sum_eq_single ((v u).idx (t u))]
  · simp [item,Games.atIndex]
  · intro i _ ne
    simp [item,ne]
  · simp

end CubicHP.Machine.Stack
