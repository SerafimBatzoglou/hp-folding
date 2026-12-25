module

public import SquareFold.SingleCases
public import SquareFold.Single290
public import SquareFold.LinkBridge

/-! Add request 62 with the singleton bonus. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithSingles.single_earned (a : p.WithSingles)
    (ok : SquareFold.Middle.afterSingle i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterLink i with
  | false => exact a.toWithLinks.link_earned e fit
  | true =>
    apply a.single_paid _ fit
    have h : i = 290 := by
      simpa only [SquareFold.Middle.afterSingle,e,Bool.true_and,decide_eq_false_iff_not,not_not] using ok
    subst i
    exact SquareFold.Middle.SingleScan.case290

def AfterSingle (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterSingle i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithSingles.single_finish (a : p.WithSingles) (r : p.AfterSingle) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterSingle i with
  | false => exact a.single_earned e fit
  | true => exact r i e w fit g

end Plans

theorem single_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterSingle i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,g⟩ := single_exists
  have a := g line base
  exact ⟨_,a.toWithLinks.toWithReturns.toWithDualCuts.toWithSites.toWithSlots.toWithSwing.toWithMass.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.single_earned n b⟩

theorem Plans.WithSingles.single_competes {p : Plans} (a : p.WithSingles)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredSingle w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  rcases h with old|high
  · exact a.toWithLinks.link_competes sm w old g
  obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
  exact payment_suffices (by omega) (by omega) eq (a.single_earned (single_budget eq high)) g

theorem single_words :
    ∃ p : Plans, p.WithSingles ∧ ∀ w, CoveredSingle w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,g⟩ := single_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak (combine extra (combine more (combine pair (combine window (combine half (combine four (combine five (combine six (combine seven base))))))))))
  have a : p.WithSingles := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.single_competes rfl w h (asFold q legalQ)

theorem single_budgets :
    ∃ p : Plans, p.WithSingles ∧ ∀ w, (CoveredLink w ∨ 62 ≤ budget w ∧ budget w ≤ 63) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := single_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w h
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
