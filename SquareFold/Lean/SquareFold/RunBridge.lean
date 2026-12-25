module

public import SquareFold.RunScore
public import SquareFold.RunTable
public import SquareFold.SurplusBridge

/-! Add the two largest-bin trials to the existing competition.
An arbitrary later candidate can still be included. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

def PeakSearch (p : Candidate) : Prop :=
  ∀ w c, let r := arms w c
         Peaks (preferred r.1 r.2) r.1 r.2 (score c (p w c))

theorem peak_exists : ∃ p : Candidate, PeakSearch p := by
  let h := fun w c => peak_witness w c (preferred (arms w c).1 (arms w c).2)
  exact ⟨fun w c => Classical.choose (h w c),fun w c => Classical.choose_spec (h w c)⟩

namespace Plans

structure WithRuns (p : Plans) : Prop extends Budgeted p where
  peaks : PeakSearch p.middle
  actual : ∀ w c, RealIncidence (arms w c).1 (arms w c).2 (score c (p.middle w c))

theorem withRuns_of_winners {base draw restore peak : Candidate}
    (seed : Seeded base) (t : PaysWinner draw) (r : Prior.Pays restore) (k : PeakSearch peak)
    (interval : (w : Word) → Fold w) (other : Candidate) :
    (regroup interval base draw restore (combine peak other)).WithRuns := by
  refine ⟨budgeted_of_winners seed t r _ _,?_,?_⟩
  · intro w c
    apply (k w c).raise
    change score c (peak w c) ≤
      score c (combine base (combine draw (combine restore (combine peak other))) w c)
    unfold combine
    rw [select_score,select_score,select_score,select_score]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  intro w c
  exact winner_incidence t (compare_draw draw w c base (combine restore (combine peak other)))

variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithRuns.run_paid (a : p.WithRuns)
    (ok : SquareFold.Middle.runIndex i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.chosen fit pop (SquareFold.Middle.run_checked ok)
  have bound := comp.run_score (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.peaks w _) (a.prior w _) test
  unfold score at bound
  omega

theorem WithRuns.earned (a : p.WithRuns)
    (ok : SquareFold.Middle.afterRuns i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.pending i with
  | false => exact a.toBudgeted.earned e fit
  | true =>
    apply a.run_paid _ fit
    simpa [SquareFold.Middle.afterRuns,e] using ok

def AfterRuns (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterRuns i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithRuns.finish (a : p.WithRuns) (r : p.AfterRuns) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterRuns i with
  | false => exact a.earned e fit
  | true => exact r i e w fit g

end Plans

theorem runs_exist :
    ∃ base draw restore peak : Candidate, ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore (combine peak other)).WithRuns := by
  obtain ⟨base,draw,restore,s,t,r,_⟩ := regrouped_exists
  obtain ⟨peak,k⟩ := peak_exists
  exact ⟨base,draw,restore,peak,Plans.withRuns_of_winners s t r k⟩

theorem runs_witness :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterRuns i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,g⟩ := runs_exist
  have a := g line base
  exact ⟨_,a.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.earned n b⟩

end SquareFold
