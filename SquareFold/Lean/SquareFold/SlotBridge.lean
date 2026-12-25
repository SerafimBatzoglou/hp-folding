module

public import SquareFold.SlotCases
public import SquareFold.Slot19

/-! Add request 116. The parity result now covers all counts
from 49 upwards without exceptional budgets. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithSlots.slot_earned (a : p.WithSlots)
    (ok : SquareFold.Middle.afterSlot i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterCorner i with
  | false => exact a.toWithSwing.corner_earned e fit
  | true =>
    apply a.slot_paid _ fit
    have h : i = 19 := by
      simpa only [SquareFold.Middle.afterSlot,e,Bool.true_and,decide_eq_false_iff_not,not_not] using ok
    subst i
    exact SquareFold.Middle.SlotScan.case19

def AfterSlot (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterSlot i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithSlots.slot_finish (a : p.WithSlots) (r : p.AfterSlot) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterSlot i with
  | false => exact a.slot_earned e fit
  | true => exact r i e w fit g

end Plans

theorem slot_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterSlot i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,g⟩ := slot_exists
  have a := g line base
  exact ⟨_,a.toWithSwing.toWithMass.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.slot_earned n b⟩

theorem Plans.WithSlots.slot_competes {p : Plans} (a : p.WithSlots)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredSlot w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredPriority w
  · exact a.toWithSwing.toWithMass.toWithBlocks.toWithBoth.toWithPriority.competes sm w z g
  have top : budget w < 261 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  rcases h with tiny|high|⟨mid,i,eq,ok⟩
  · exact (z (Or.inl tiny)).elim
  · obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
    have ok := slot_budget eq high
    exact payment_suffices (by omega) (by omega) eq (a.slot_earned ok) g
  exact payment_suffices mid (by omega) eq (a.slot_earned ok) g

theorem slot_words :
    ∃ p : Plans, p.WithSlots ∧ ∀ w, CoveredSlot w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,g⟩ := slot_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak (combine extra (combine more (combine pair (combine window base)))))
  have a : p.WithSlots := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.slot_competes rfl w h (asFold q legalQ)

theorem slot_parities :
    ∃ p : Plans, p.WithSlots ∧ ∀ w, (lo w ≤ 14 ∨ lo w = 42 ∨ 49 ≤ lo w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := slot_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w (covered_slot h)
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
