module

public import SquareFold.ArcCases
public import SquareFold.Arc5
public import SquareFold.SingleBridge

/-! Add request 76 with two center blocks. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithArcs.arc_earned (a : p.WithArcs)
    (ok : SquareFold.Middle.afterArc i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterSingle i with
  | false => exact a.toWithSingles.single_earned e fit
  | true =>
    apply a.arc_paid _ fit
    have h : i = 5 := by
      simpa only [SquareFold.Middle.afterArc,e,Bool.true_and,decide_eq_false_iff_not,not_not] using ok
    subst i
    exact SquareFold.Middle.ArcScan.case5

def AfterArc (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterArc i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithArcs.arc_finish (a : p.WithArcs) (r : p.AfterArc) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterArc i with
  | false => exact a.arc_earned e fit
  | true => exact r i e w fit g

end Plans

theorem arc_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterArc i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,g⟩ := arc_exists
  have a := g line base
  exact ⟨_,a.toWithSingles.toWithLinks.toWithReturns.toWithDualCuts.toWithSites.toWithSlots.toWithSwing.toWithMass.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.arc_earned n b⟩

theorem Plans.WithArcs.arc_competes {p : Plans} (a : p.WithArcs)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredArc w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  rcases h with old|high
  · exact a.toWithSingles.single_competes sm w old g
  obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
  exact payment_suffices (by omega) (by omega) eq (a.arc_earned (arc_budget eq high)) g

theorem arc_words :
    ∃ p : Plans, p.WithArcs ∧ ∀ w, CoveredArc w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,g⟩ := arc_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak (combine extra (combine more (combine pair (combine window (combine half (combine four (combine five (combine six (combine seven (combine eight base)))))))))))
  have a : p.WithArcs := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.arc_competes rfl w h (asFold q legalQ)

theorem arc_budgets :
    ∃ p : Plans, p.WithArcs ∧ ∀ w, (CoveredSingle w ∨ 76 ≤ budget w ∧ budget w ≤ 78) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := arc_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w h
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
