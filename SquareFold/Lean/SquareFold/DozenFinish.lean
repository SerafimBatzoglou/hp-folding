module

public import SquareFold.DozenCases
public import SquareFold.Dozen2
public import SquareFold.WideArcFinish

/-! Add request 67 using the equal arms. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithDozens.dozen_earned (a : p.WithDozens)
    (ok : SquareFold.Middle.afterDozen i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterWideArc i with
  | false => exact a.toWithWideArcs.wide_arc_earned e fit
  | true =>
    apply a.dozen_paid _ fit
    have h : i = 2 := by
      simpa only [SquareFold.Middle.afterDozen,e,Bool.true_and,decide_eq_false_iff_not,not_not] using ok
    subst i
    exact SquareFold.Middle.DozenScan.case2

def AfterDozen (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterDozen i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithDozens.dozen_finish (a : p.WithDozens) (r : p.AfterDozen) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterDozen i with
  | false => exact a.dozen_earned e fit
  | true => exact r i e w fit g

end Plans

theorem dozen_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterDozen i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,nine,ten,g⟩ := dozen_exists
  have a := g line base
  exact ⟨_,a.toWithWideArcs.toWithArcs.toWithSingles.toWithLinks.toWithReturns.toWithDualCuts.toWithSites.toWithSlots.toWithSwing.toWithMass.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.dozen_earned n b⟩

theorem Plans.WithDozens.dozen_competes {p : Plans} (a : p.WithDozens)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredDozen w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  rcases h with old|high
  · exact a.toWithWideArcs.wide_arc_competes sm w old g
  obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
  exact payment_suffices (by omega) (by omega) eq (a.dozen_earned (dozen_budget eq high)) g

theorem dozen_words :
    ∃ p : Plans, p.WithDozens ∧ ∀ w, CoveredDozen w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,nine,ten,g⟩ := dozen_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak (combine extra (combine more (combine pair (combine window (combine half (combine four (combine five (combine six (combine seven (combine eight (combine nine (combine ten base)))))))))))))
  have a : p.WithDozens := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.dozen_competes rfl w h (asFold q legalQ)

theorem dozen_budgets :
    ∃ p : Plans, p.WithDozens ∧ ∀ w, (CoveredWideArc w ∨ budget w = 67) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := dozen_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w h
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
