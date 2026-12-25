module

public import CubicHP.ExplicitSource

/-! Concrete uniform functions for both finite-field codes in the
    conditional approximation theorem. The tester premise is unchanged in form. -/
@[expose] public section
namespace CubicHP.Tower

open Clause Constraint Alphabet Threshold BinarySource Ratios

variable {J k s : ℕ} {l m : Fin J → ℕ} {n : ℕ}

def target (R : ℕ) (U : System l m k s n) : Word :=
  word (components U) (labels (Q R k s) J)

def solution (R : ℕ) (I : Instance Candidate) (U : System l m k s n)
    (f : Fold (target R U)) : Candidate :=
  answer I (components U) (readAnswers U) (labels (Q R k s) J)
    (ready (Q R k s) 36 J).big f

theorem guarantee (R k s A : ℕ) (pa : 0 < A) :
    let g := ratioIso (Q R k s) 36 pa
    ∀ x : Factor,
    let v := precision A x
    let J := tests A v
    ∀ (I : Instance Candidate) (n : ℕ) (l m : Fin J → ℕ) (U : System l m k s n),
      I.ratio A 1 I.seed →
      Bounded I n →
      (∀ i, TestsFor (U i) (fun y => predicate I n (v+1) v i.val y = true) R) →
      (∀ f : Fold (target R U), I.feasible (solution R I U f) = true) ∧
      (∀ f : Fold (target R U), close (g x) f → meets I x (solution R I U f)) := by
  intro g x v J I n l m U seed bound tester
  have src := source_explicit U I bound tester
  constructor
  · exact fun f => I.feasible_select seed.1 _
  intro f good
  apply result pa I (Q R k s) 36 x f _ (baseline I _ seed) good
  intro near
  exact Threshold.transfer I _ _ _ (ready _ _ _) (labels_ok _ _) (Nat.succ_pos _)
    (Nat.lt_succ_self _) seed le_rfl src f (by decide) near

end CubicHP.Tower
