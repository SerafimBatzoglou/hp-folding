module

public import CubicHP.CircuitSource

/-! The explicit conditional reduction from threshold circuits. The
    amplifier is fixed before all instances, thresholds and requested ratios. -/
@[expose] public section
namespace CubicHP.Amplify

open Clause Constraint Threshold BinarySource Ratios
variable {R C J n : ℕ} (A : Amplifier R C)
  (program : Fin J → Circuit (bits n))

def Q (R : ℕ) := denominator R 3 (2*(Mix.degree*Mix.degree)) 1
def edges (i : Fin J) := Expansion.globalEdges Mix.family (formulas (rows A program) i)
def parts := compiled (rows A program) (edges A program)
def retrieve := answers (rows A program) (candidate A program) (edges A program)

def word := Threshold.word (parts A program) (Tower.labels (Q R) J)
def answer (I : Instance Candidate) (f : Fold (word A program)) :=
  Threshold.answer I (parts A program) (retrieve A program) (Tower.labels (Q R) J)
    (ready (Q R) 36 J).big f

theorem threshold_source (I : Instance Candidate) {u v : ℕ}
    (bound : Bounded I n) (correct : Represents program I u v) :
    Source I (parts A program) (retrieve A program) (Q R) 36 u v := by
  have a := test_source A program I bound correct
  have b := to_three I (rows A program) _ a
  have split := split_source I _ _ (edges A program)
    (fun i => (Expansion.local_bounds Mix.family _ Mix.family_ok).expands) b
  exact formula_source _ _ I split

include A in
theorem guarantee (B : ℕ) (pb : 0 < B) :
    let g := ratioIso (Q R) 36 pb
    ∀ x : Factor,
    let v := precision B x
    let J := tests B v
    ∀ (I : Instance Candidate) (n : ℕ) (program : Fin J → Circuit (bits n)),
      I.ratio B 1 I.seed →
      Bounded I n →
      Represents program I (v+1) v →
      (∀ f : Fold (word A program), I.feasible (answer A program I f) = true) ∧
      (∀ f : Fold (word A program), close (g x) f → meets I x (answer A program I f)) := by
  intro g x v J I n program seed bound correct
  have src := threshold_source A program I bound correct
  constructor
  · exact fun _ => I.feasible_select seed.1 _
  intro f good
  apply result pb I (Q R) 36 x f _ (baseline I _ seed) good
  intro near
  exact Threshold.transfer I _ _ _ (ready _ _ _) (Tower.labels_ok _ _) (Nat.succ_pos _)
    (Nat.lt_succ_self _) seed le_rfl src f (by decide) near

end CubicHP.Amplify
