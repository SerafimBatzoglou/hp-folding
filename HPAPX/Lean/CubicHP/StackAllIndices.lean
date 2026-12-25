module

public import CubicHP.StackParseMoves

/-! Universal finite tests, with nested calls for conditions on every ordered pair. -/
@[expose] public section
namespace CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x : U → Tape}

open Amplify
variable {n : U → ℕ}

theorem Fast.allFin (a : Count k x n) (p : ∀ u, Fin (n u) → Prop)
    [∀ u, DecidablePred (p u)]
    (h : ∀ (W : Type) (g : W → U) (z : W → Tape) (j : ∀ w, Fin (n (g w))),
      Fast (fun w => k (g w)) z (fun w => x (g w)) →
      Count (fun w => k (g w)) z (fun w => (j w).val) →
      Fast (fun w => k (g w)) z (fun w => [decide (p (g w) (j w))])) :
    Fast k x (fun u => [decide (∀ i, p u i)]) := by
  have b : Fast k x (fun u => [decide (∃ i, ¬ p u i)]) := by
    refine (Fast.someIndex (fun u => Numbering.fin (n u)) (fun u i => ¬ p u i) a ?_).congr
      fun u => by simp
    intro W g z j src idx
    apply ((h W g z j src idx).map (!·)).congr
    intro w
    simp
  apply (b.map (!·)).congr
  intro u
  by_cases e : ∀ i, p u i
  · simp [e]
  · simp [e,not_forall.mp e]

theorem Fast.allPairs (a : Count k x n) (p : ∀ u, Fin (n u) → Fin (n u) → Prop)
    [∀ u i, DecidablePred (p u i)]
    (h : ∀ (W : Type) (g : W → U) (z : W → Tape) (i j : ∀ w, Fin (n (g w))),
      Fast (fun w => k (g w)) z (fun w => x (g w)) →
      Count (fun w => k (g w)) z (fun w => (i w).val) →
      Count (fun w => k (g w)) z (fun w => (j w).val) →
      Fast (fun w => k (g w)) z (fun w => [decide (p (g w) (i w) (j w))])) :
    Fast k x (fun u => [decide (∀ i j, p u i j)]) := by
  apply Fast.allFin a (fun u i => ∀ j, p u i j)
  intro W g z i src idx
  have l : Count _ _ (fun w => n (g w)) := src.trans (a.pull g)
  apply Fast.allFin l (fun w => p (g w) (i w))
  intro V f y j base num
  exact h V (g ∘ f) y (fun v => i (f v)) j (base.trans (src.pull f))
    (base.trans (idx.pull f)) num

end CubicHP.Machine.Stack
