module

public import SquareFold.ShortBudget
public import SquareFold.FinalInterior

/-! Combine a direct budget calculation on short inputs with the certified
large bound and any proof of the middle requests. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

theorem short_plans :
    ∃ p : Plans, p.small = smallSearch Circle.Short.best ∧ p.WithMixed ∧ p.Large := by
  obtain ⟨base,draw,restore,peak,extra,more,pair,window,half,four,five,six,seven,eight,nine,ten,eleven,twelve,g⟩ := mixed_exists
  let p := regroup Circle.Short.best base draw restore (combine peak (combine extra (combine more (combine pair (combine window (combine half (combine four (combine five (combine six (combine seven (combine eight (combine nine (combine ten (combine eleven (combine twelve base)))))))))))))))
  have a : p.WithMixed := g _ _
  exact ⟨p,rfl,a,a.toWithTightTurns.toWithDozens.toWithWideArcs.toWithArcs.toWithSingles.toWithLinks.toWithReturns.toWithDualCuts.toWithSites.toWithSlots.toWithSwing.toWithMass.toWithBlocks.toWithBoth.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large⟩

namespace Plans

variable {p : Plans}

theorem by_budget (l : p.Large) (m : p.Middle) (w : Word)
    (small : budget w ≤ 60 → target (optimum w) ≤ (p.small w).score) :
    target (optimum w) ≤ (p.run w).score := by
  have e := optimum_bound w
  have d := budget_le w
  rw [target_iff,run]
  split
  · rename_i h
    have := l w h
    have := restore (p.large w) (selected_sub w (cap w))
    omega
  · rename_i h
    split
    · rename_i b
      have t : budget w ≤ 900 := by unfold cap at d; split at d <;> omega
      obtain ⟨i,eq⟩ := finite_cover b t
      have q := m i w
      rw [eq] at q
      have r := q ((request_le b).trans d) (request_special b)
      have v : target (budget w) ≤ (p.middle w (request (budget w))).score :=
        r.trans (restore _ (selected_sub w _))
      rw [target_iff] at v
      omega
    · exact (target_iff _ _).mp (small (by omega))

theorem direct_rounded (l : p.Large) (m : p.Middle) (w : Word)
    (small : budget w ≤ 60 → ∀ g : Fold w, 69*g.score ≤ 200*(p.small w).score) :
    ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
      (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  refine ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩
  rw [contacts_score,Binary.preserves]
  exact by_budget l m w fun b => (target_iff _ _).mpr (small b (best_exists w).choose)

theorem direct_certified (l : p.Large) (m : p.Middle)
    (sm : p.small = smallSearch Circle.Short.best) (cert : Circle.Short.Scores)
    (time : p.Efficient) : Certified := by
  refine ⟨p.answer,time,fun w => ?_⟩
  obtain ⟨f,h,ok,v⟩ := direct_rounded l m w (by rw [sm]; exact Circle.Short.cover cert w)
  refine ⟨f,h,ok,fun q hq => ?_⟩
  change 69 * contacts w (asFold q hq).pos ≤ _
  rw [contacts_score]
  have := (asFold q hq).le_optimum
  omega

end Plans

end SquareFold
