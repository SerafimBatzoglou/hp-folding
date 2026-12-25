module

public import CubicHP.RationalLoss

/-! One invertible change of ratios for the full conditional reduction.
    The map is fixed before the input instance or requested ratio. -/
@[expose] public section
namespace CubicHP.Ratios
open Threshold

open Witness Clause Constraint
theorem guarantee (R k D H A : ℕ) (pa : 0 < A) :
    let Q := denominator (32*R) k D H
    let g := ratioIso Q 36 pa
    ∀ x : Factor,
    let v := precision A x
    let u := v+1
    let J := tests A v
    let r := parameter Q 36 J
    ∃ γ : Code.Family r, ∀ (W : Type) (I : Instance W) (l m d e : Fin J → ℕ)
        (T : ∀ i, Tests (l i) (m i) k) (pos : ∀ i, 0 < d i)
        (unpack : ∀ i, Assignment (d i) → W)
        (inputs : ∀ i, Fin (length (d i)) → Fin (m i))
        (E : ∀ i, Edges (formulas T i) (e i)),
      I.ratio A 1 I.seed →
      (∀ i : Fin J, (∃ x, I.test u v i.val x = true) →
        ∃ b, I.test u v i.val (unpack i b) = true) →
      (∀ i, Tester (T i) (inputs i) (fun y => verify I pos unpack u v i y = true) R) →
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
  obtain ⟨γ,ok⟩ := Witness.from_tests R k D H A u v (Nat.succ_pos _) (Nat.lt_succ_self _)
  refine ⟨γ,?_⟩
  intro W I l m d e T pos unpack inputs E seed reps tester localE
  obtain ⟨feas,solve⟩ := ok W I l m d e T pos unpack inputs E seed reps tester localE
  exact ⟨feas,fun f near => result pa I Q 36 x f _ (baseline I _ seed) near (solve f)⟩

end CubicHP.Ratios
