module

public import SquareFold.LinkCases
public import SquareFold.Link4
public import SquareFold.ShiftBridge

/-! Add request 73 with the linked readings and rounded bill. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithLinks.link_earned (a : p.WithLinks)
    (ok : SquareFold.Middle.afterLink i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterShift i with
  | false => exact a.toWithReturns.shift_earned e fit
  | true =>
    apply a.link_paid _ fit
    have h : i = 4 := by
      simpa only [SquareFold.Middle.afterLink,e,Bool.true_and,decide_eq_false_iff_not,not_not] using ok
    subst i
    exact SquareFold.Middle.LinkScan.case4

def AfterLink (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterLink i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithLinks.link_finish (a : p.WithLinks) (r : p.AfterLink) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterLink i with
  | false => exact a.link_earned e fit
  | true => exact r i e w fit g

end Plans

theorem link_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterLink i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,g⟩ := link_exists
  have a := g line base
  exact ⟨_,a.toWithReturns.toWithDualCuts.toWithSites.toWithSlots.toWithSwing.toWithMass.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.link_earned n b⟩

theorem Plans.WithLinks.link_competes {p : Plans} (a : p.WithLinks)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredLink w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  rcases h with old|high
  · exact a.toWithReturns.shift_competes sm w old g
  obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
  exact payment_suffices (by omega) (by omega) eq (a.link_earned (link_budget eq high)) g

theorem link_words :
    ∃ p : Plans, p.WithLinks ∧ ∀ w, CoveredLink w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,g⟩ := link_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak (combine extra (combine more (combine pair (combine window (combine half (combine four (combine five (combine six base)))))))))
  have a : p.WithLinks := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.link_competes rfl w h (asFold q legalQ)

theorem link_parities :
    ∃ p : Plans, p.WithLinks ∧ ∀ w, (lo w ≤ 14 ∨ lo w = 36 ∨ (39 ≤ lo w ∧ lo w ≤ 42) ∨ 46 ≤ lo w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := link_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w (covered_link h)
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
