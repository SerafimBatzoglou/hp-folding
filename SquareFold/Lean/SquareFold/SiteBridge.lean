module

public import SquareFold.SiteCases
public import SquareFold.Site6
public import SquareFold.SlotBridge

/-! Add request 79 by bisecting the X sites. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithSites.site_earned (a : p.WithSites)
    (ok : SquareFold.Middle.afterSite i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterSlot i with
  | false => exact a.toWithSlots.slot_earned e fit
  | true =>
    apply a.site_paid _ fit
    have h : i = 6 := by
      simpa only [SquareFold.Middle.afterSite,e,Bool.true_and,decide_eq_false_iff_not,not_not] using ok
    subst i
    exact SquareFold.Middle.SiteScan.case6

def AfterSite (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterSite i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithSites.site_finish (a : p.WithSites) (r : p.AfterSite) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterSite i with
  | false => exact a.site_earned e fit
  | true => exact r i e w fit g

end Plans

theorem site_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterSite i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,g⟩ := site_exists
  have a := g line base
  exact ⟨_,a.toWithSlots.toWithSwing.toWithMass.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.site_earned n b⟩

theorem Plans.WithSites.site_competes {p : Plans} (a : p.WithSites)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredSite w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredPriority w
  · exact a.toWithSlots.toWithSwing.toWithMass.toWithBlocks.toWithBoth.toWithPriority.competes sm w z g
  have top : budget w < 261 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  rcases h with tiny|high|⟨mid,i,eq,ok⟩
  · exact (z (Or.inl tiny)).elim
  · obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
    have ok := site_budget eq high
    exact payment_suffices (by omega) (by omega) eq (a.site_earned ok) g
  exact payment_suffices mid (by omega) eq (a.site_earned ok) g

theorem site_words :
    ∃ p : Plans, p.WithSites ∧ ∀ w, CoveredSite w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,g⟩ := site_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak (combine extra (combine more (combine pair (combine window (combine half base))))))
  have a : p.WithSites := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.site_competes rfl w h (asFold q legalQ)

theorem site_parities :
    ∃ p : Plans, p.WithSites ∧ ∀ w, (lo w ≤ 14 ∨ lo w = 39 ∨ lo w = 42 ∨ 49 ≤ lo w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := site_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w (covered_site h)
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
