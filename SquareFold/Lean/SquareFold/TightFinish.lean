module

public import SquareFold.SeventyFinish
public import SquareFold.Triangle10

/-! Simultaneous coverage of all middle requests except 61 and 64. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithTightTurns.earned (a : p.WithTightTurns)
    (ok : SquareFold.Middle.afterTight i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) :=
  a.tight_earned SquareFold.Middle.TriangleScan.case10
    SquareFold.Middle.TightTurnScan.case3 ok fit

theorem WithTightTurns.tight_finish (a : p.WithTightTurns) (r : p.AfterTight) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterTight i with
  | false => exact a.earned e fit
  | true => exact r i e w fit g

end Plans

theorem tight_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterTight i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,nine,ten,eleven,g⟩ := tight_turn_exists
  have a := g line base
  exact ⟨_,a.toWithDozens.toWithWideArcs.toWithArcs.toWithSingles.toWithLinks.toWithReturns.toWithDualCuts.toWithSites.toWithSlots.toWithSwing.toWithMass.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.earned n b⟩

theorem Plans.WithTightTurns.tight_competes {p : Plans} (a : p.WithTightTurns)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredTight w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  have disj : CoveredSeventy w ∨ 90 ≤ budget w ∧ budget w ≤ 92 := by
    unfold CoveredSeventy
    rcases h with (old|high)|high
    · exact .inl (.inl old)
    · exact .inr high
    exact .inl (.inr high)
  rcases disj with old|high
  · exact a.seventy_competes sm w old g
  obtain ⟨i,eq⟩ := finite_cover (show 61 ≤ budget w by omega) (by omega)
  have done := ninety_budget eq high
  exact payment_suffices (by omega) (by omega) eq
    (a.earned (by simp only [Middle.afterTight,done,Bool.false_and])) g

theorem tight_words :
    ∃ p : Plans, p.WithTightTurns ∧ ∀ w, CoveredTight w →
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
  exact a.tight_competes rfl w h (asFold q legalQ)

theorem tight_budgets :
    ∃ p : Plans, p.WithTightTurns ∧ ∀ w, CoveredTight w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := tight_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w h
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

theorem covered_now (w : Word)
    (b : budget w ≤ 31 ∨ 62 ≤ budget w ∧ budget w ≤ 63 ∨ 67 ≤ budget w) :
    CoveredTight w := by
  unfold CoveredTight CoveredNinety CoveredDozen CoveredWideArc CoveredArc CoveredSingle
    CoveredLink CoveredShift
  omega

theorem verified_budgets :
    ∃ p : Plans, p.WithTightTurns ∧ ∀ w, (budget w ≤ 31 ∨ 62 ≤ budget w ∧ budget w ≤ 63 ∨
        67 ≤ budget w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,h⟩ := tight_budgets
  exact ⟨p,a,fun w b => h w (covered_now w b)⟩

end SquareFold
