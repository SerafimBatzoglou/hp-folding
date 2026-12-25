module

public import CubicHP.AlphabetTests

/-! Compose the finite-alphabet conversion with the rational reduction. -/
@[expose] public section
namespace CubicHP.Alphabet

open Witness Clause Constraint Ratios Threshold
theorem guarantee (R k s D H A : ℕ) (pa : 0 < A) :
    let Q := denominator (32*R) (width k s) D H
    let g := ratioIso Q 36 pa
    ∀ x : Factor,
    let v := precision A x
    let u := v+1
    let J := tests A v
    let r := parameter Q 36 J
    ∃ γ : Code.Family r, ∀ (W : Type) (I : Instance W) (l m d e : Fin J → ℕ)
        (U : ∀ i, Queries (l i) (length (d i)) (m i) k s) (pos : ∀ i, 0 < d i)
        (unpack : ∀ i, Assignment (d i) → W)
        (E : ∀ i, Edges (formulas (fun j => binary (U j)) i) (e i)),
      let T := fun i => binary (U i)
      let inputs := fun i => designated (t := length (d i)) (m i) s
      I.ratio A 1 I.seed →
      (∀ i : Fin J, (∃ x, I.test u v i.val x = true) →
        ∃ b, I.test u v i.val (unpack i b) = true) →
      (∀ i, TestsFor (U i) (fun y => verify I pos unpack u v i y = true) R) →
      (∀ i, (E i).Local D H) →
        (∀ f : Fold (word (compiled T E) γ),
          I.feasible (answer I (compiled T E)
            (answers T (retrieve (fun i => witnessCode (pos i)) unpack inputs) E)
            γ (ready Q 36 J).big f) = true) ∧
        (∀ f : Fold (word (compiled T E) γ), close (g x) f →
          meets I x (answer I (compiled T E)
            (answers T (retrieve (fun i => witnessCode (pos i)) unpack inputs) E)
            γ (ready Q 36 J).big f)) := by
  intro Q g x v u J r
  obtain ⟨γ,ok⟩ := Ratios.guarantee R (width k s) D H A pa x
  refine ⟨γ,?_⟩
  intro W I l m d e U pos unpack E T inputs seed reps tester localE
  exact ok W I l _ d e T pos unpack inputs E seed reps
    (fun i => converted (U i) (tester i)) localE

end CubicHP.Alphabet
