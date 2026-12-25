module
public import TriAPX.GateAddress

/-! Deterministic APX-hardness and a fixed gap at saturation for
unrestricted triangular HP folding. Both statements include the
TM0 time bounds. -/
@[expose] public section
namespace TriAPX.Binary
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Ratios CubicHP.BinarySource

theorem solutionFast {T : Task} (A : T.Approximation) (H : Hardware T) :
    SolutionTime A H :=
  solution_of_decoder A H Program.decoderTime

theorem machines {T : Task} (A : T.Approximation) (H : Hardware T) :
    (reduction A H).Effective :=
  effective A H (solutionFast A H)

/-- Binary encoding preserves the optimum comparison for every open
walk, even if its initial coordinate is not the origin. -/
theorem compare {s : Candidate} (r : Factor) (f : Fold (word s)) :
    meets (hp s) r (encode f) ↔ (optimum (word s) : ℚ) ≤ r.val * f.score := by
  rw [hp,performance r (recovers f),Transfer.close,preserves]

/-- The instance restrictions hold on the output. The factor
implication quantifies over unrestricted folds with no side data. -/
theorem unrestricted (T : Task) (A : T.Approximation) :
    ∃ F : Maps T, F.Correct ∧ F.Effective ∧ ∀ r x,
      Isolated (word (F.target r x)) ∧ 0 < ceiling (word (F.target r x)) ∧
      (∀ y, T.feasible x.val (F.solution r x y) = true) ∧
      ∀ f : Fold (word (F.target r x)),
        (optimum (word (F.target r x)) : ℚ) ≤ (F.ratio r).val * f.score →
        let z := F.solution r x (encode f)
        T.feasible x.val z = true ∧ ∀ y, T.feasible x.val y = true →
          if T.maximize then (T.value x.val y : ℚ) ≤ r.val * T.value x.val z
          else (T.value x.val z : ℚ) ≤ r.val * T.value x.val y := by
  obtain ⟨H⟩ := hardware A
  let F := reduction A H
  have c : F.Correct := correct A H
  refine ⟨F,c,machines A H,fun r x => ?_⟩
  have s : Isolated (word (F.target r x)) ∧ 0 < ceiling (word (F.target r x)) := by
    simp only [F,reduction,word_bits]
    exact Transfer.shape A H r x
  exact ⟨s.1,s.2,valid A H r x,fun f near => c.close r x (encode f) ((compare _ f).mpr near)⟩

/-- The PTAS reduction from every APX machine task. -/
theorem apxHard : APXHard := by
  intro T A
  obtain ⟨F,c,e,_⟩ := unrestricted T A
  exact ⟨F,c,e⟩

end TriAPX.Binary

/-- The two headline claims, with no geometric, PCP or machine premises. -/
theorem TriAPX.hardness : TriAPX.Binary.APXHard ∧ TriAPX.Decision.FixedGapHard :=
  ⟨TriAPX.Binary.apxHard,TriAPX.Decision.fixedGap⟩
