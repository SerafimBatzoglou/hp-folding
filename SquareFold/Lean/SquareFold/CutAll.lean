module

public import SquareFold.CutMax
public import SquareFold.CutExtensions

/-! The same bounded-crossing candidate satisfies every payment comparison
of the middle proof. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP SquareFold.Units

variable (i : (w : Word) → Fold w)

theorem best_withBoth : (bestPlans i).WithBoth := by
  refine ⟨best_withPriority i,?_⟩
  intro w c
  obtain ⟨f,h⟩ := complete_prices_up w c
  exact h.raise (best_score c f)

theorem best_withBlocks : (bestPlans i).WithBlocks := by
  refine ⟨best_withBoth i,?_⟩
  intro w c r
  obtain ⟨f,h⟩ := blocks_witness_up w c
  exact (h r).raise (best_score c f)

theorem best_withMass : (bestPlans i).WithMass := by
  refine ⟨best_withBlocks i,?_⟩
  intro w c
  obtain ⟨f,h⟩ := mass_witness_up w c
  exact h.raise (best_score c f)

theorem best_withSwing : (bestPlans i).WithSwing := by
  refine ⟨best_withMass i,?_⟩
  intro w c r
  obtain ⟨f,h⟩ := Swing.witness_up w c
  exact (h r).raise (best_score c f)

theorem best_withSlots : (bestPlans i).WithSlots := by
  refine ⟨best_withSwing i,?_⟩
  intro w c r
  obtain ⟨f,h⟩ := Swing.slot_witness_up w c
  exact (h r).raise (best_score c f)

theorem best_withSites : (bestPlans i).WithSites := by
  refine ⟨best_withSlots i,?_⟩
  intro w c r
  obtain ⟨f,h⟩ := site_witness_up w c
  exact (h r).raise (best_score c f)

theorem best_withDualCuts : (bestPlans i).WithDualCuts := by
  refine ⟨best_withSites i,?_⟩
  intro w c r
  obtain ⟨f,h⟩ := Swing.cap_witness_up w c
  exact (h r).raise (best_score c f)

theorem best_withReturns : (bestPlans i).WithReturns := by
  refine ⟨best_withDualCuts i,?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro w c r
    obtain ⟨f,h⟩ := Swing.rank_witness_up w c
    exact (h r).raise (best_score c f)
  · intro w c r
    obtain ⟨f,h⟩ := Swing.free_witness_up w c
    exact (h r).raise (best_score c f)
  · intro w c r
    obtain ⟨f,h⟩ := return_witness_up w c
    exact return_raise (h r) (best_score c f)
  · intro w c r
    obtain ⟨f,h⟩ := shift_witness_up w c
    exact (h r).raise (best_score c f)

theorem best_withLinks : (bestPlans i).WithLinks := by
  refine ⟨best_withReturns i,?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro w c r
    obtain ⟨f,h⟩ := Swing.small_rank_witness_up w c
    exact (h r).raise (best_score c f)
  · intro w c r
    obtain ⟨f,h⟩ := Swing.pair_witness_up w c
    exact (h r).raise (best_score c f)
  · intro w c r
    obtain ⟨f,h⟩ := Swing.triple_witness_up w c
    exact (h r).raise (best_score c f)
  · intro w c r
    obtain ⟨f,h⟩ := six_witness_up w c
    exact (h r).raise (best_score c f)

theorem best_withSingles : (bestPlans i).WithSingles := by
  refine ⟨best_withLinks i,?_⟩
  intro w c r
  obtain ⟨f,h⟩ := Swing.short_rank_witness_up w c
  exact (h r).raise (best_score c f)

theorem best_withArcs : (bestPlans i).WithArcs := by
  refine ⟨best_withSingles i,?_⟩
  intro w c r low
  obtain ⟨f,h⟩ := arc_witness_up w c
  exact h r (lt_of_le_of_lt (best_score c f) low)

theorem best_withWideArcs : (bestPlans i).WithWideArcs := by
  refine ⟨best_withArcs i,?_⟩
  intro w c r low
  obtain ⟨f,h⟩ := wide_arc_witness_up w c
  exact h r (lt_of_le_of_lt (best_score c f) low)

theorem best_withDozens : (bestPlans i).WithDozens := by
  refine ⟨best_withWideArcs i,?_⟩
  intro w c r low
  obtain ⟨f,h⟩ := dozen_witness_up w c
  exact h r (lt_of_le_of_lt (best_score c f) low)

theorem best_withTightTurns : (bestPlans i).WithTightTurns := by
  refine ⟨best_withDozens i,?_⟩
  intro w c r low
  obtain ⟨f,h⟩ := tight_witness_up w c
  exact h r (lt_of_le_of_lt (best_score c f) low)

theorem best_withMixed : (bestPlans i).WithMixed := by
  refine ⟨best_withTightTurns i,?_⟩
  intro w c
  obtain ⟨f,a,b⟩ := mixed_witness_up w c
  exact ⟨fun r h => a r (lt_of_le_of_lt (best_score c f) h),
    fun r W h => b r W (lt_of_le_of_lt (best_score c f) h)⟩

end SquareFold.Sweep
