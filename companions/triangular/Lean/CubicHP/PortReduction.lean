module

public import CubicHP.PortBounds

/-! One expander family for every variable, threshold and instance.
    Only the source data and the finite-alphabet tester remain instance-specific. -/
@[expose] public section
namespace CubicHP.Expansion

open Alphabet Witness Clause Constraint Ratios Threshold
theorem guarantee (R k s D H A : ℕ) (pa : 0 < A)
    {p : ℕ} (G : Steps p) (expand : Family G D H) :
    let Q := denominator (32*R) (Alphabet.width k s) D H
    let g := ratioIso Q 36 pa
    ∀ x : Factor,
    let v := precision A x
    let u := v+1
    let J := tests A v
    let r := parameter Q 36 J
    ∃ γ : Code.Family r, ∀ (W : Type) (I : Instance W) (l m d : Fin J → ℕ)
        (U : ∀ i, Queries (l i) (length (d i)) (m i) k s) (pos : ∀ i, 0 < d i)
        (unpack : ∀ i, Assignment (d i) → W),
      let T := fun i => binary (U i)
      let E := fun i => globalEdges G (formulas T i)
      let inputs := fun i => designated (t := length (d i)) (m i) s
      I.ratio A 1 I.seed →
      (∀ i : Fin J, (∃ x, I.test u v i.val x = true) →
        ∃ b, I.test u v i.val (unpack i b) = true) →
      (∀ i, TestsFor (U i) (fun y => verify I pos unpack u v i y = true) R) →
        (∀ f : Fold (word (compiled T E) γ),
          I.feasible (answer I (compiled T E)
            (answers T (retrieve (fun i => witnessCode (pos i)) unpack inputs) E)
            γ (ready Q 36 J).big f) = true) ∧
        (∀ f : Fold (word (compiled T E) γ), close (g x) f →
          meets I x (answer I (compiled T E)
            (answers T (retrieve (fun i => witnessCode (pos i)) unpack inputs) E)
            γ (ready Q 36 J).big f)) := by
  intro Q g x v u J r
  obtain ⟨γ,ok⟩ := Alphabet.guarantee R k s D H A pa x
  refine ⟨γ,?_⟩
  intro W I l m d U pos unpack T E inputs seed reps tester
  exact ok W I l m d _ U pos unpack E seed reps tester (fun i => local_bounds G _ expand)

end CubicHP.Expansion
