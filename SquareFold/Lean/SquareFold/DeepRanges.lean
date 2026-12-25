module

public import SquareFold.CertifiedRanges
public import SquareFold.DeepBridge

/-! Word-level guarantee, including the decoded answer and every
competing legal walk, for the expanded range. -/
@[expose] public section
namespace SquareFold
open SquareHP

/-- A union of proved ranges. The last alternative retains every
proved intermediate request below the uniform cutoff. -/
def CoveredDeep (w : Word) : Prop :=
  budget w ≤ 31 ∨ 319 ≤ budget w ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterDepth i = false)

theorem covered_159 {w : Word} (h : lo w ≤ 14 ∨ 159 ≤ lo w) : CoveredDeep w := by
  have e := budget_le w
  have z : 2*lo w+1 ≤ cap w ∧ cap w ≤ 2*lo w+2 := by unfold cap; split <;> omega
  rcases h with small|big
  · exact Or.inl (by omega)
  right
  left
  unfold budget special
  split <;> omega

theorem Plans.WithRuns.competes {p : Plans} (a : p.WithRuns)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredDeep w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : Covered w
  · exact a.toBudgeted.competes sm w z g
  have mid : 61 ≤ budget w := by
    rcases h with t|t|t
    · exact (z (Or.inl t)).elim
    · omega
    · exact t.1
  have t : budget w < 461 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  have e := budget_bound g
  have d := budget_le w
  have l : lo w < 450 := by unfold budget special cap at t; split_ifs at t <;> omega
  rw [Plans.run]
  split
  · omega
  have done : ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterDepth i = false := by
    rcases h with tiny|high|⟨_,ok⟩
    · omega
    · have t : budget w ≤ 900 := by unfold cap at d; split at d <;> omega
      obtain ⟨i,eq⟩ := finite_cover mid t
      exact ⟨i,eq,Middle.depth_target (by rw [eq]; dsimp only [target]; omega)⟩
    exact ok
  obtain ⟨i,eq,ok⟩ := done
  have b := a.deep_earned (w := w) ok
  rw [eq] at b
  have v : target (budget w) ≤ (p.middle w (request (budget w))).score :=
    (b ((request_le mid).trans d)).trans (restore _ (selected_sub w _))
  rw [target_iff] at v
  omega

theorem depth_words :
    ∃ p : Plans, p.WithRuns ∧ ∀ w, CoveredDeep w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,g⟩ := runs_exist
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak base)
  have a : p.WithRuns := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.competes rfl w h (asFold q legalQ)

end SquareFold
