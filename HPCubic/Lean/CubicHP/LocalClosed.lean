module

public import CubicHP.Trials.All

/-! Close the numerical induction and the full mixed local price
comparison. What remains is the physical construction of the two
solvers and the proof of their scores. -/
@[expose] public section
namespace CubicHP.Ratio

namespace LocalPlan

/-- Consecutive first three marks need no phase restriction. At a
late enough position, pool just the last two from the origin. -/
theorem Chain.Rules.three_pool {c : Chain} (h : c.Rules) (l : 3 ≤ c.n)
    (x : c.site 2 = c.site 1+1) (y : c.site 3 = c.site 2+1)
    (z : c.score 3 ≤ 6) : c.excess 3 ≤ 45 := by
  have := h.empty
  have := h.first
  have g₁ := h.gap 1 (by decide) (by omega)
  have g₂ := h.gap 2 (by decide) (by omega)
  have g₃ := h.gap 3 (by decide) l
  norm_num at g₁ g₂ g₃
  by_cases early : c.site 3 ≤ 13
  · have := h.capacity 3 l
    split_ifs at * <;> omega
  have a := h.single 0 1 (by decide) (by omega)
  have b := h.pool 0 2 3 (by decide) (by decide) l
  have f := h.step 1 (by decide) (by omega)
  have := h.ordered 1 3 (by decide) l
  have m := Rect.mono (show c.score 1-c.score 0 ≤ 6 by omega)
  have n := Rect.mono (show c.score 3-c.score 0+3*(c.site 3-c.site 2) ≤ 9 by omega)
  have p : Rect.sites 6 = 9 ∧ Rect.supply 6 = 9 ∧
      Rect.sites 9 = 12 ∧ Rect.supply 9 = 12 := by decide
  dsimp only at b
  simp only [show 1-1 = (0:ℕ) by decide] at f
  simp only [show 2-1 = (1:ℕ) by decide] at b
  split_ifs at * <;> omega

theorem chain_bound : Chain.Bound := Chain.of_exclusions Chain.Cases.all_cases

theorem certificate : Certificate := Chain.validate chain_bound

theorem no_failure : FiniteLocal := check certificate

theorem decisions_valid (w : Word) : (decisions w).valid w := valid no_failure w

end LocalPlan

theorem physical_suffices (walks : Physical LocalPlan.plans) : Target :=
  remaining_suffices ⟨LocalPlan.decisions,LocalPlan.timed,fun w _ => LocalPlan.decisions_valid w,walks⟩

end CubicHP.Ratio
