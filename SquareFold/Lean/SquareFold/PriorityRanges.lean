module

public import SquareFold.DeepRanges
public import SquareFold.PriorityBridge

/-! Decode the output and compare with arbitrary legal competitors.
The plans at this stage still use choice. -/
@[expose] public section
namespace SquareFold
open SquareHP

def CoveredPriority (w : Word) : Prop :=
  budget w ≤ 31 ∨ 261 ≤ budget w ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterPriority i = false)

theorem covered_130 {w : Word} (h : lo w ≤ 14 ∨ 130 ≤ lo w) : CoveredPriority w := by
  rcases h with tiny|big
  · exact Or.inl (by have := budget_le w; unfold cap at this; split at this <;> omega)
  right
  left
  unfold budget special cap
  split_ifs <;> omega

theorem Plans.payment_suffices {p : Plans} {w : Word} {i : Fin 292}
    (low : 61 ≤ budget w) (high : budget w < 461)
    (eq : entry i = (request (budget w),target (budget w)))
    (b : (entry i).1 ≤ cap w →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  have l : lo w < 450 := by unfold budget special cap at high; split_ifs at high <;> omega
  rw [Plans.run,ite_eq_right (by omega : ¬450 ≤ lo w),ite_eq_left low]
  rw [eq] at b
  have v : target (budget w) ≤ (p.middle w (request (budget w))).score :=
    (b ((request_le low).trans (budget_le w))).trans (restore _ (selected_sub w _))
  rw [target_iff] at v
  have := budget_bound g
  omega

theorem Plans.WithPriority.competes {p : Plans} (a : p.WithPriority)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredPriority w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredDeep w
  · exact a.toWithRuns.competes sm w z g
  have top : budget w < 319 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  rcases h with tiny|high|⟨mid,i,eq,ok⟩
  · exact (z (Or.inl tiny)).elim
  · obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
    have ok := SquareFold.Middle.priority_target (i := i) (by rw [eq]; dsimp only [target]; omega)
    exact payment_suffices (by omega) (by omega) eq (a.priority_earned ok) g
  exact payment_suffices mid (by omega) eq (a.priority_earned ok) g

theorem priority_words :
    ∃ p : Plans, p.WithPriority ∧ ∀ w, CoveredPriority w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,g⟩ := priority_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak base)
  have a : p.WithPriority := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.competes rfl w h (asFold q legalQ)

end SquareFold
