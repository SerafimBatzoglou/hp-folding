module

public import SquareHP.ReadSelected

/-! Unconditional deterministic APX-hardness of unrestricted square HP.
    The same effective maps serve both binary answers and every physical fold. -/
@[expose] public section
namespace SquareHP
open CubicHP.Machine

/-- Every APX task admits a deterministic PTAS-reduction to the square
    task. No geometric, decoding, or machine implementation assumptions. -/
theorem square_hp_apx_hard : Binary.APXHard :=
  Binary.IO.list_sufficient Binary.IO.list_programs

/-- Expand the source quantifier and the approximation guarantee on the
    unrestricted lattice. Each reduction works for all rational requests
    and every fold, also when the target optimum is zero. -/
theorem square_hp_reduction :
    Nonempty Binary.task.Verifier ∧
    ∀ U : Task, U.Approximation →
      ∃ F : Maps U, Binary.Correct F ∧ F.Effective ∧
        ∀ r x, ∀ f : Fold (Binary.word (F.target r x)),
          let y := F.solution r x (Binary.encode f)
          U.feasible x.val y = true ∧
          ((optimum (Binary.word (F.target r x)) : ℚ) ≤ (F.ratio r).val * f.score →
            ∀ z, U.feasible x.val z = true →
            if U.maximize then (U.value x.val z : ℚ) ≤ r.val * U.value x.val y
            else (U.value x.val y : ℚ) ≤ r.val * U.value x.val z) := by
  refine ⟨Binary.Machines.verification,?_⟩
  intro U B
  obtain ⟨F,c,e⟩ := square_hp_apx_hard U B
  exact ⟨F,c,e,fun r x f => ⟨c.feasible r x _,fun h =>
    (c.close r x _ ((Binary.compare _ f).mpr h)).2⟩⟩

end SquareHP
