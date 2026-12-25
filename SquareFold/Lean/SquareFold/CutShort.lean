module

public import SquareFold.CutPlan
public import SquareFold.ShortSecond

/-! The short-budget comparison is attainable by a polynomial tape
machine for every verified threshold. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP Circle

theorem line_thin (w : Word) : Thin (line w).pos 12 := by
  intro y
  exact ⟨∅,by simp,fun _ _ _ _ => Iff.rfl⟩

theorem apply_thin {w : Word} (s : Finset (Idx w)) (p : Option (Plan s.card)) :
    Thin (applyPlan s p).pos 12 := by
  cases p with
  | none => exact line_thin w
  | some q =>
    simp only [applyPlan]
    split
    · exact draw_plan q _
    exact line_thin w

theorem candidate_thin (f : Picker) (w : Word) (m j : ℕ) :
    Thin (candidate f w m j).pos 12 := by
  simp only [candidate]
  split
  · exact apply_thin _ _
  exact line_thin w

theorem interval_thin (f : Picker) (w : Word) : Thin (interval f w).pos 12 :=
  Thin.sweep (fun m => Thin.sweep (candidate_thin f w m) 2) 26

theorem best_thin (w : Word) : Thin (Short.best w).pos 12 :=
  (interval_thin _ w).better ((apply_thin _ _).better (apply_thin _ _))

theorem small_thin (w : Word) : Thin (smallSearch Short.best w).pos 12 := by
  unfold smallSearch
  split
  · exact (fan_thin w).grow (by decide)
  exact best_thin w

theorem short_comparison {B : ℕ} (h : Short.Through B) (w : Word) (b : budget w ≤ B) :
    ∃ q, legal w q ∧ Thin q 12 ∧ 69*optimum w ≤ 200*contacts w q := by
  refine ⟨_,walk_ok _,small_thin w,?_⟩
  rw [contacts_score]
  exact h w b (best_exists w).choose

theorem short_machine {B : ℕ} (h : Short.Through B) : Within (fun w => budget w ≤ B) :=
  within (short_comparison h)

theorem machine37 : Within (fun w => budget w ≤ 37) :=
  short_machine Short.through37

end SquareFold.Sweep
