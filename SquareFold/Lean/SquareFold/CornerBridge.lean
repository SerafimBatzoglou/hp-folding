module

public import SquareFold.CornerCases
public import SquareFold.Corner13
public import SquareFold.Corner14
public import SquareFold.Corner291

/-! All three finite comparisons use the same selected sites,
cut prices and search plan. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithSwing.corner_earned (a : p.WithSwing)
    (ok : SquareFold.Middle.afterCorner i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterExactMark i with
  | false => exact a.exact_mark_earned e fit
  | true =>
    apply a.corner_paid _ fit
    have h : i = 13 ∨ i = 14 ∨ i = 291 := by
      simp only [SquareFold.Middle.afterCorner,e,Bool.true_and,decide_eq_false_iff_not] at ok
      tauto
    rcases h with rfl|rfl|rfl
    · exact SquareFold.Middle.CornerScan.case13
    · exact SquareFold.Middle.CornerScan.case14
    exact SquareFold.Middle.CornerScan.case291

def AfterCorner (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterCorner i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithSwing.corner_finish (a : p.WithSwing) (r : p.AfterCorner) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterCorner i with
  | false => exact a.corner_earned e fit
  | true => exact r i e w fit g

end Plans

theorem corner_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterCorner i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,g⟩ := swing_exists
  have a := g line base
  exact ⟨_,a.toWithMass.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.corner_earned n b⟩

theorem Plans.WithSwing.corner_competes {p : Plans} (a : p.WithSwing)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredCorner w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredPriority w
  · exact a.toWithMass.toWithBlocks.toWithBoth.toWithPriority.competes sm w z g
  have top : budget w < 261 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  rcases h with tiny|high|⟨mid,i,eq,ok⟩
  · exact (z (Or.inl tiny)).elim
  · obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
    have ok := corner_budget eq high
    exact payment_suffices (by omega) (by omega) eq (a.corner_earned ok) g
  exact payment_suffices mid (by omega) eq (a.corner_earned ok) g

theorem corner_words :
    ∃ p : Plans, p.WithSwing ∧ ∀ w, CoveredCorner w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,g⟩ := swing_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak (combine extra (combine more (combine pair base))))
  have a : p.WithSwing := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.corner_competes rfl w h (asFold q legalQ)

theorem corner_parities :
    ∃ p : Plans, p.WithSwing ∧ ∀ w, (lo w ≤ 14 ∨ lo w = 42 ∨ (49 ≤ lo w ∧ lo w ≤ 56) ∨ 59 ≤ lo w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := corner_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w (covered_corner h)
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
