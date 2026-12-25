module

public import SquareFold.CutFinish
public import SquareFold.Mixed64R

/-! The second large numerical comparison closes all budgets from 62 on. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP Circle

theorem sixtyFour : Middle.Last64 := Middle.MixedScan.right

theorem above61 (w : Word) (lo : 62 ≤ budget w) : Witness w := by
  by_cases old : budget w ≤ 63 ∨ 67 ≤ budget w
  · exact long_comparison w (by omega)
  have eq : entry 1 = (request (budget w),target (budget w)) := by
    have e : budget w = 64 ∨ budget w = 65 ∨ budget w = 66 := by omega
    rcases e with e|e|e <;> rw [e] <;> decide
  apply compare
  rw [target_iff]
  exact Plans.payment_suffices (p := comparison) (by omega) (by omega) eq
    ((best_withMixed Short.best).at64 Units.opposite sixtyFour) (best_exists w).choose

theorem timed_above61 {B : ℕ} (sm : Short.Through B) :
    Within (fun w => budget w ≤ B ∨ 62 ≤ budget w) := by
  apply within (K := 12)
  intro w h
  rcases h with small|other
  · exact short_comparison sm w small
  exact above61 w other

theorem timed37_62 : Within (fun w => budget w ≤ 37 ∨ 62 ≤ budget w) :=
  timed_above61 Short.through37

end SquareFold.Sweep
