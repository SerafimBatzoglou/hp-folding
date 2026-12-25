module

public import CubicHP.AllSizes

/-! The HP transfer using the constructed expanders. The remaining
    testing premise concerns only the encoded binary verifier. -/
@[expose] public section
namespace CubicHP.BinarySource

open Expansion Alphabet Witness Clause Constraint Ratios Threshold
theorem from_assignment_tests (R k s A : ℕ) (pa : 0 < A) :
    let D := 2*(Mix.degree*Mix.degree)
    let Q := denominator (32*R) (Alphabet.width k s) D 1
    let g := ratioIso Q 36 pa
    ∀ x : Factor,
    let v := precision A x
    let u := v+1
    let J := tests A v
    let r := parameter Q 36 J
    ∃ γ : Code.Family r, ∀ (I : Instance Candidate) (n : ℕ) (l m : Fin J → ℕ)
        (U : ∀ i, Queries (l i) (length (bits n)) (m i) k s),
      let lengths := fun _ : Fin J => bits n
      let enc := fun _ : Fin J => extract n
      let valid : ∀ i, 0 < lengths i := fun _ => pos n
      let T := fun i => binary (U i)
      let E := fun i => globalEdges Mix.family (formulas T i)
      let inputs := fun i => designated (t := length (bits n)) (m i) s
      I.ratio A 1 I.seed →
      Bounded I n →
      (∀ i, TestsFor (U i) (fun y => verify I valid enc u v i y = true) R) →
        (∀ f : Fold (word (compiled T E) γ),
          I.feasible (answer I (compiled T E)
            (answers T (retrieve (fun i => witnessCode (valid i)) enc inputs) E)
            γ (ready Q 36 J).big f) = true) ∧
        (∀ f : Fold (word (compiled T E) γ), close (g x) f →
          meets I x (answer I (compiled T E)
            (answers T (retrieve (fun i => witnessCode (valid i)) enc inputs) E)
            γ (ready Q 36 J).big f)) :=
  guarantee R k s _ 1 A pa Mix.family Mix.family_ok

end CubicHP.BinarySource
