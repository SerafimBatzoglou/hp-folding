module

public import CubicHP.BoundedBits

/-! Approximation transfer for bounded binary candidates. No separate
    encoding completeness, formula or instance-specific expansion premises. -/
@[expose] public section
namespace CubicHP.BinarySource

open Expansion Alphabet Witness Clause Constraint Ratios Threshold
theorem guarantee (R k s D H A : ℕ) (pa : 0 < A)
    {p : ℕ} (G : Steps p) (expand : Family G D H) :
    let Q := denominator (32*R) (Alphabet.width k s) D H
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
      let E := fun i => globalEdges G (formulas T i)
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
            γ (ready Q 36 J).big f)) := by
  intro Q g x v u J r
  obtain ⟨γ,ok⟩ := Expansion.guarantee R k s D H A pa G expand x
  refine ⟨γ,?_⟩
  intro I n l m U lengths enc valid T E inputs seed bound tester
  exact ok Candidate I l m lengths U valid enc seed (fun i => represents I bound u v i.val) tester

end CubicHP.BinarySource
