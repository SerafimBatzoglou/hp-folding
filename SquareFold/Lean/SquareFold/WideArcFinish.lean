module

public import SquareFold.WideArcCases
public import SquareFold.WideArc9
public import SquareFold.ArcFinish

/-! Add request 87 using the equal arms. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithWideArcs.wide_arc_earned (a : p.WithWideArcs)
    (ok : SquareFold.Middle.afterWideArc i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterArc i with
  | false => exact a.toWithArcs.arc_earned e fit
  | true =>
    apply a.wide_arc_paid _ fit
    have h : i = 9 := by
      simpa only [SquareFold.Middle.afterWideArc,e,Bool.true_and,decide_eq_false_iff_not,not_not] using ok
    subst i
    exact SquareFold.Middle.WideArcScan.case9

def AfterWideArc (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterWideArc i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithWideArcs.wide_arc_finish (a : p.WithWideArcs) (r : p.AfterWideArc) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterWideArc i with
  | false => exact a.wide_arc_earned e fit
  | true => exact r i e w fit g

end Plans

theorem wide_arc_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterWideArc i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,nine,g⟩ := wide_arc_exists
  have a := g line base
  exact ⟨_,a.toWithArcs.toWithSingles.toWithLinks.toWithReturns.toWithDualCuts.toWithSites.toWithSlots.toWithSwing.toWithMass.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.wide_arc_earned n b⟩

theorem Plans.WithWideArcs.wide_arc_competes {p : Plans} (a : p.WithWideArcs)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredWideArc w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  rcases h with old|high
  · exact a.toWithArcs.arc_competes sm w old g
  obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
  exact payment_suffices (by omega) (by omega) eq (a.wide_arc_earned (wide_arc_budget eq high)) g

theorem wide_arc_words :
    ∃ p : Plans, p.WithWideArcs ∧ ∀ w, CoveredWideArc w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,nine,g⟩ := wide_arc_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak (combine extra (combine more (combine pair (combine window (combine half (combine four (combine five (combine six (combine seven (combine eight (combine nine base))))))))))))
  have a : p.WithWideArcs := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.wide_arc_competes rfl w h (asFold q legalQ)

theorem wide_arc_budgets :
    ∃ p : Plans, p.WithWideArcs ∧ ∀ w, (CoveredArc w ∨ 87 ≤ budget w ∧ budget w ≤ 89) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := wide_arc_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w h
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
