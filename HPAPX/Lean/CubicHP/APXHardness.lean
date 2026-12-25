module

public import CubicHP.StackTowerSymbolProgram

/-! Deterministic APX-hardness for the unrestricted simple-cubic HP problem under PTAS reductions. -/
@[expose] public section
namespace CubicHP.Machine

/-- Every binary optimization task with an APX witness admits a deterministic
PTAS reduction to one unrestricted simple-cubic HP word. -/
theorem unrestricted_cubic_hp_apx_hard : APXHard :=
  Stack.Coding.of_symbols Stack.BinaryTower.symbols

/-- The same target has polynomially balanced solutions, a polynomial
feasibility test and a polynomial-time binary objective. -/
theorem unrestricted_cubic_hp_certificate : Nonempty hp.Verifier ∧ APXHard :=
  ⟨Stack.Walks.verification, unrestricted_cubic_hp_apx_hard⟩

/-- Expose the guarantee directly on physical folds. A single reduction works
for every requested ratio and every valid input, including zero optima. -/
theorem unrestricted_walk_transfer (T : Task) (A : T.Approximation) :
    ∃ F : Maps T, F.Correct ∧ F.Effective ∧
      ∀ r x, ∀ f : Fold (Direction.word (F.target r x)),
      let y := F.solution r x (Direction.encode f)
      T.feasible x.val y = true ∧
      ((optimum (Direction.word (F.target r x)) : ℚ) ≤ (F.ratio r).val * f.score →
        ∀ z, T.feasible x.val z = true →
          if T.maximize then (T.value x.val z : ℚ) ≤ r.val * T.value x.val y
          else (T.value x.val y : ℚ) ≤ r.val * T.value x.val z) := by
  obtain ⟨F,correct,effective⟩ := unrestricted_cubic_hp_apx_hard T A
  refine ⟨F,correct,effective,?_⟩
  intro r x f y
  refine ⟨correct.feasible r x _ (Direction.feasible f),?_⟩
  intro h
  have near := (Direction.performance (F.ratio r) (Direction.recovers f)).mpr
    (by unfold Ratios.close; rw [Direction.preserves]; exact h)
  exact (correct.close r x _ near).2

end CubicHP.Machine
