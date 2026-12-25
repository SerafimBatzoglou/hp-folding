module

public import SquareFold.CutShort
public import SquareFold.CutAll

/-! All geometric and algorithmic steps for 69/200. The remaining
hypotheses are comparisons of finite tables. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP Circle

noncomputable def comparison := bestPlans Short.best

theorem comparison_thin (w : Word) : Thin (comparison.run w).pos 12 := by
  rw [Plans.run]
  split
  · exact best_thin_all w (cap w)
  split
  · exact best_thin_all w _
  exact small_thin w

theorem comparison_large : comparison.Large :=
  (best_withPriority Short.best).toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large

theorem comparison_middle (a : Middle.Last61) (b : Middle.Last64) : comparison.Middle :=
  (best_withMixed Short.best).complete_middle a b

def Witness (w : Word) :=
  ∃ q, legal w q ∧ Thin q 12 ∧ 69*optimum w ≤ 200*contacts w q

theorem compare (w : Word) (h : target (optimum w) ≤ (comparison.run w).score) :
    Witness w := by
  refine ⟨_,walk_ok _,comparison_thin w,?_⟩
  rw [contacts_score]
  exact (target_iff _ _).mp h

theorem long_comparison (w : Word) (l : 62 ≤ budget w ∧ budget w ≤ 63 ∨ 67 ≤ budget w) :
    Witness w := by
  let p := bestPlans (interval Search.pick)
  have h := (best_withTightTurns (interval Search.pick)).tight_competes rfl w
    (covered_now w (by omega)) (best_exists w).choose
  have eq : comparison.run w = p.run w := by
    have ge : 61 ≤ budget w := by omega
    simp only [Plans.run,ge,↓reduceIte]
    rfl
  apply compare
  rw [eq,target_iff]
  exact h

theorem timed_ranges {B : ℕ} (sm : Short.Through B) :
    Within (fun w => budget w ≤ B ∨ 62 ≤ budget w ∧ budget w ≤ 63 ∨ 67 ≤ budget w) := by
  apply within (K := 12)
  intro w h
  rcases h with small|other
  · exact short_comparison sm w small
  exact long_comparison w other

theorem timed37 : Within (fun w => budget w ≤ 37 ∨
    62 ≤ budget w ∧ budget w ≤ 63 ∨ 67 ≤ budget w) :=
  timed_ranges Short.through37

theorem remaining_middle (a : Middle.Last61) (b : Middle.Last64)
    (w : Word) (l : 61 ≤ budget w) : Witness w :=
  compare w (Plans.by_budget comparison_large (comparison_middle a b) w (by intro; omega))

theorem timed_middle (a : Middle.Last61) (b : Middle.Last64) {B : ℕ}
    (sm : Short.Through B) : Within (fun w => budget w ≤ B ∨ 61 ≤ budget w) := by
  apply within (K := 12)
  intro w h
  rcases h with small|other
  · exact short_comparison sm w small
  exact remaining_middle a b w other

theorem certified_of_comparisons (a : Middle.Last61) (b : Middle.Last64)
    (sm : ∀ w, budget w ≤ 60 → Witness w) : Certified := by
  apply Time.of_thin (K := 12)
  intro w
  by_cases l : budget w ≤ 60
  · exact sm w l
  exact remaining_middle a b w (by omega)

theorem certified_of_tables (a : Middle.Last61) (b : Middle.Last64)
    (sm : Short.Through 60) : Certified :=
  certified_of_comparisons a b (short_comparison sm)

end SquareFold.Sweep
