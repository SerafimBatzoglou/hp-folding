module

public import SquareFold.TightCases
public import SquareFold.TightTurn3

/-! Add request 70 using the two close-turn tests. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterSeventy (i : Fin 292) :=
  afterDozen i && decide (i ≠ 3)

theorem seventy_list :
    ((List.finRange 292).filter afterSeventy).map Fin.val =
      [0,1,10] := by decide +kernel

theorem afterSeventy_count :
    ((List.finRange 292).filter afterSeventy).length = 3 ∧
    ((List.finRange 292).filter fun i => !afterSeventy i).length = 289 := by decide +kernel

theorem seventy_limits : (List.finRange 292).all (fun i =>
    !afterSeventy i || decide ((entry i).1 ≠ 70)) = true := by decide +kernel

theorem seventy_target {i : Fin 292} (eq : (entry i).1 = 70) : afterSeventy i = false := by
  have h := List.all_eq_true.mp seventy_limits i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithTightTurns.seventy_earned (a : p.WithTightTurns)
    (ok : SquareFold.Middle.afterSeventy i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterDozen i with
  | false => exact a.toWithDozens.dozen_earned e fit
  | true =>
    apply a.tight_paid _ fit
    have h : i = 3 := by
      simpa only [SquareFold.Middle.afterSeventy,e,Bool.true_and,decide_eq_false_iff_not,not_not] using ok
    subst i
    exact SquareFold.Middle.TightTurnScan.case3

def AfterSeventy (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterSeventy i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithTightTurns.seventy_finish (a : p.WithTightTurns) (r : p.AfterSeventy) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterSeventy i with
  | false => exact a.seventy_earned e fit
  | true => exact r i e w fit g

end Plans

def CoveredSeventy (w : Word) : Prop := CoveredDozen w ∨ 70 ≤ budget w ∧ budget w ≤ 72

theorem seventy_budget {w : Word} {i : Fin 292}
    (eq : entry i = (request (budget w),target (budget w)))
    (high : 70 ≤ budget w ∧ budget w ≤ 72) : Middle.afterSeventy i = false := by
  apply Middle.seventy_target
  rw [eq]
  rcases (show budget w = 70 ∨ budget w = 71 ∨ budget w = 72 by omega) with e|e|e <;> rw [e] <;> decide

theorem seventy_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterSeventy i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,nine,ten,eleven,g⟩ := tight_turn_exists
  have a := g line base
  exact ⟨_,a.toWithDozens.toWithWideArcs.toWithArcs.toWithSingles.toWithLinks.toWithReturns.toWithDualCuts.toWithSites.toWithSlots.toWithSwing.toWithMass.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.seventy_earned n b⟩

theorem Plans.WithTightTurns.seventy_competes {p : Plans} (a : p.WithTightTurns)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredSeventy w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  rcases h with old|high
  · exact a.toWithDozens.dozen_competes sm w old g
  obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
  exact payment_suffices (by omega) (by omega) eq (a.seventy_earned (seventy_budget eq high)) g

theorem seventy_words :
    ∃ p : Plans, p.WithTightTurns ∧ ∀ w, CoveredSeventy w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,nine,ten,eleven,g⟩ := tight_turn_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak (combine extra (combine more (combine pair (combine window (combine half (combine four (combine five (combine six (combine seven (combine eight (combine nine (combine ten (combine eleven base))))))))))))))
  have a : p.WithTightTurns := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.seventy_competes rfl w h (asFold q legalQ)

theorem seventy_budgets :
    ∃ p : Plans, p.WithTightTurns ∧ ∀ w, (CoveredDozen w ∨ 70 ≤ budget w ∧ budget w ≤ 72) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := seventy_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w h
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
