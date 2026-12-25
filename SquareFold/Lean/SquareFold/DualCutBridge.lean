module

public import SquareFold.DualCutCases
public import SquareFold.DualCut7
public import SquareFold.SiteBridge

/-! Add request 82 by combining both product bounds and both cuts. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithDualCuts.dual_cut_earned (a : p.WithDualCuts)
    (ok : SquareFold.Middle.afterDualCut i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterSite i with
  | false => exact a.toWithSites.site_earned e fit
  | true =>
    apply a.dual_cut_paid _ fit
    have h : i = 7 := by
      simpa only [SquareFold.Middle.afterDualCut,e,Bool.true_and,decide_eq_false_iff_not,not_not] using ok
    subst i
    exact SquareFold.Middle.DualCutScan.case7

def AfterDualCut (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterDualCut i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithDualCuts.dual_cut_finish (a : p.WithDualCuts) (r : p.AfterDualCut) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterDualCut i with
  | false => exact a.dual_cut_earned e fit
  | true => exact r i e w fit g

end Plans

theorem dual_cut_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterDualCut i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,g⟩ := dual_cut_exists
  have a := g line base
  exact ⟨_,a.toWithSites.toWithSlots.toWithSwing.toWithMass.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.dual_cut_earned n b⟩

theorem Plans.WithDualCuts.dual_cut_competes {p : Plans} (a : p.WithDualCuts)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredDualCut w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredPriority w
  · exact a.toWithSites.toWithSlots.toWithSwing.toWithMass.toWithBlocks.toWithBoth.toWithPriority.competes sm w z g
  have top : budget w < 261 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  rcases h with tiny|high|⟨mid,i,eq,ok⟩
  · exact (z (Or.inl tiny)).elim
  · obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
    have ok := dual_cut_budget eq high
    exact payment_suffices (by omega) (by omega) eq (a.dual_cut_earned ok) g
  exact payment_suffices mid (by omega) eq (a.dual_cut_earned ok) g

theorem dual_cut_words :
    ∃ p : Plans, p.WithDualCuts ∧ ∀ w, CoveredDualCut w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,g⟩ := dual_cut_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak (combine extra (combine more (combine pair (combine window (combine half (combine four base)))))))
  have a : p.WithDualCuts := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.dual_cut_competes rfl w h (asFold q legalQ)

theorem dual_cut_parities :
    ∃ p : Plans, p.WithDualCuts ∧ ∀ w, (lo w ≤ 14 ∨ (39 ≤ lo w ∧ lo w ≤ 42) ∨ 49 ≤ lo w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := dual_cut_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w (covered_dual_cut h)
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
