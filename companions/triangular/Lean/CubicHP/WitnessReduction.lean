module

public import CubicHP.Recognize

/-! Concrete witness code in the conditional approximation theorem.
    The remaining tester premise names the actual Boolean verifier. -/
@[expose] public section
namespace CubicHP.Witness
open Polynomial Clause Constraint

open Threshold
theorem from_tests (R k D H A u v : ℕ) (pv : 0 < v) (vu : v < u) :
    let J := tests A v
    let Q := denominator (32*R) k D H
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
        (∀ f : Fold (word (compiled T E) γ), Approx f 1 (2^r) →
          I.ratio u v (answer I (compiled T E)
            (answers T (retrieve (fun i => witnessCode (pos i)) unpack inputs) E)
            γ (ready Q 36 J).big f)) := by
  intro J Q r
  obtain ⟨γ,ok⟩ := from_tester R k D H A u v pv vu
  refine ⟨γ,?_⟩
  intro W I l m d e T pos unpack inputs E seed reps tester localE
  apply ok W I l m d _ e T (fun i => witnessCode (pos i)) unpack inputs E seed _ localE
  refine ⟨fun i => length_pos _,reps,?_⟩
  intro i
  have eq := funext fun y => propext (verify_iff I pos unpack u v i y)
  rw [← eq]
  exact tester i

end CubicHP.Witness
