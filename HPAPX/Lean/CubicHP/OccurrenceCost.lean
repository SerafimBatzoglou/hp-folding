module

public import CubicHP.OccurrenceGame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Count invalid rows and rounded occurrences separately using the same set of failed ports. -/
@[expose] public section
namespace CubicHP.Normalize

open Amplify Clause Expansion
variable (P : Problem) {d n : ℕ} (h : P.rows ≤ n)
  (f : ∀ k, Port k d → Port k d) (inj : ∀ k, Function.Injective (f k))
  (x : Fin n → Triple)

def back := Edges.round (layout P) (copies P h x)
def invalid := Finset.univ.filter (fun i => P.data.accepts i (row P h x i) ≠ true)

theorem invalid_cost [NeZero d] :
    (invalid P h x).card ≤ (faults P h f inj x).card := by
  refine Finset.card_le_card_of_injOn (fun i => liftPos h ((i,0),0)) ?_ ?_
  · intro i m
    by_contra e
    exact (Finset.mem_filter.mp m).2 ((correct_at P h f inj x (i,0) 0).mp e).1
  · intro i _ j _ eq
    exact congrArg (fun p => p.1.1) (lift_inj h eq)

theorem broken_cost :
    ((globalEdges (Mix.destinations f) (layout P)).broken (copies P h x)).card ≤
      (faults P h f inj x).card := by
  refine Finset.card_le_card_of_injOn (fun j => liftPos h (serial.symm j)) ?_
    ((lift_inj h).comp serial.symm.injective).injOn
  intro j m
  by_contra e
  exact (Finset.mem_filter.mp m).2 ((correct_at P h f inj x (serial.symm j).1 (serial.symm j).2).mp e).2

theorem rounded_cost :
    P.errors (back P h x) ≤
      (invalid P h x).card + (Edges.minority (layout P) (copies P h x)).card := by
  let T := Edges.minority (layout P) (copies P h x)
  have sub : Constraint.violations P.data (back P h x) ⊆ invalid P h x ∪ T.image Prod.fst := by
    intro i m
    by_contra e
    have a := (not_or.mp (mt Finset.mem_union.mpr e))
    have eq : Constraint.read P.data (back P h x) i = row P h x i := by
      funext j
      have no : (i,j) ∉ T := fun mem => a.2 (Finset.mem_image.mpr ⟨_,mem,rfl⟩)
      simp only [T,Edges.minority,Finset.mem_filter,Finset.mem_univ,true_and,ne_eq,not_not,bit_at] at no
      exact no.symm
    have t := (Finset.mem_filter.mp m).2
    rw [eq] at t
    exact a.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))

theorem total_cost [NeZero d] {b : ℕ} (exp : Family (Mix.destinations f) b 1) :
    P.errors (back P h x) ≤ 2 * (faults P h f inj x).card := by
  have ex := (local_bounds _ (layout P) exp).expands
  have z := ex.small _ (Edges.half (layout P) (copies P h x))
  rw [one_mul] at z
  rw [two_mul]
  exact (rounded_cost P h x).trans (Nat.add_le_add (invalid_cost P h f inj x)
    (z.trans ((Finset.card_le_card (Edges.cut_broken _)).trans (broken_cost P h f inj x))))

end CubicHP.Normalize
