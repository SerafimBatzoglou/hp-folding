module

public import SquareFold.BudgetFinish
public import SquareFold.Short15W12

/-! Add the first new balanced certificate to the unconditional ranges. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Circle.Short

def Through (B : ℕ) := ∀ w, budget w ≤ B → ∀ g : Fold w,
    69*g.score ≤ 200*(smallSearch best w).score

theorem extend {B m W : ℕ} (old : Through B) (cert : Orbit.AtScore m W)
    (a : 3 ≤ m) (b : m ≤ 28) (threshold : 2*m+1 ≤ firstCap W)
    (start : firstCap W ≤ B+1) : Through (200*W/69) := by
  intro w h g
  by_cases l : budget w ≤ B
  · exact old w l g
  have := next w cert a b threshold (by omega)
  have := budget_bound g
  omega

theorem through34 : Through 34 :=
  extend (B := 31) start Orbit.Short15W12.covered (by decide) (by decide)
    (by decide) (by decide)

end Circle.Short

theorem as_far_as {B : ℕ} (s : Circle.Short.Through B) (bound : B ≤ 60) :
    ∃ p : Plans, p.WithMixed ∧ ∀ w, (budget w ≤ B ∨ 62 ≤ budget w ∧ budget w ≤ 63 ∨
        67 ≤ budget w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,nine,ten,eleven,twelve,g⟩ := mixed_exists
  let p := regroup Circle.Short.best base draw restore (combine peak (combine extra (combine more (combine pair (combine window (combine half (combine four (combine five (combine six (combine seven (combine eight (combine nine (combine ten (combine eleven (combine twelve base)))))))))))))))
  have a : p.WithMixed := g _ _
  let q := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak (combine extra (combine more (combine pair (combine window (combine half (combine four (combine five (combine six (combine seven (combine eight (combine nine (combine ten (combine eleven (combine twelve base)))))))))))))))
  have d : q.WithMixed := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  rw [contacts_score,Binary.preserves]
  let f := (best_exists w).choose
  suffices 69*f.score ≤ 200*(p.run w).score by
    change 69 * optimum w ≤ _ at this
    omega
  by_cases l : budget w ≤ B
  · have lo' : lo w < 450 := by
      unfold budget cap at l
      split_ifs at l <;> omega
    rw [Plans.run,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact s w l f
  have t : CoveredTight w := covered_now w (by omega)
  have z := d.toWithTightTurns.tight_competes rfl w t f
  have e : p.run w = q.run w := by
    have ge : 61 ≤ budget w := by omega
    simp only [Plans.run,ge,↓reduceIte]
    rfl
  rw [e]
  exact z

theorem verified34 :
    ∃ p : Plans, p.WithMixed ∧ ∀ w, (budget w ≤ 34 ∨ 62 ≤ budget w ∧ budget w ≤ 63 ∨
        67 ≤ budget w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos :=
  as_far_as Circle.Short.through34 (by decide)

end SquareFold
