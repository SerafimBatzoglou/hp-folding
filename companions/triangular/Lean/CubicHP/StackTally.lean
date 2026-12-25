module

public import CubicHP.StackConcat

/-! Count exact satisfying entries over a varying finite index type using only the numbered table. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open Amplify
variable {U R : Type} {k : U → R} {x : U → Tape}
    {V : U → Type} [∀ u, Fintype (V u)]

theorem Count.filter (v : ∀ u, Numbering (V u)) (p : ∀ u, V u → Prop)
    [∀ u, DecidablePred (p u)] (a : Count k x (fun u => (v u).n))
    (h : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, V (f w)),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (Games.atIndex (fun w => v (f w)) j) →
      Fast (fun w => k (f w)) z (fun w => [decide (p (f w) (j w))])) :
    Count k x (fun u => (Finset.univ.filter (p u)).card) := by
  let item := fun u i => unary (if p u ((v u).idx.symm i) then 1 else 0)
  have t : Table k x (fun u => List.ofFn (item u)) := by
    apply Table.ofFn a
    intro W f z j src idx
    have c := h W f z (fun w => (v (f w)).idx.symm (j w)) src (by
      exact idx.congr fun w => by simp [Games.atIndex])
    apply (c.guard (.const _ _ (unary 1)) (.const _ _ [])).congr
    intro w
    by_cases e : p (f w) ((v (f w)).idx.symm (j w)) <;> simp [item,e]
  apply (Count.len t.joined).congr
  intro u
  rw [Finset.card_filter,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  simp only [item,Function.comp_def,unary_length]
  exact (v u).idx.symm.sum_comp (fun i => if p u i then 1 else 0)

end CubicHP.Machine.Stack
