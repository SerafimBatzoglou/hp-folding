module

public import SquareFold.PriorityScore
public import SquareFold.PriorityTable
public import SquareFold.DeepBridge

/-! Use the priority trial itself for both original bin guarantees. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

def PrioritySearch (p : Candidate) : Prop :=
  ∀ w c, let r := arms w c
         Priority (preferred r.1 r.2) r.1 r.2 (score c (p w c))

theorem priority_search : ∃ p : Candidate, PrioritySearch p := by
  let h := fun w c => Units.priority_witness w c (preferred (arms w c).1 (arms w c).2)
  exact ⟨fun w c => Classical.choose (h w c),fun w c => Classical.choose_spec (h w c)⟩

namespace Plans

structure WithPriority (p : Plans) : Prop extends WithRuns p where
  priority : PrioritySearch p.middle

theorem withPriority_of_winners {base draw restore peak : Candidate}
    (seed : Seeded base) (t : PaysWinner draw) (r : Prior.Pays restore) (k : PrioritySearch peak)
    (interval : (w : Word) → Fold w) (other : Candidate) :
    (regroup interval base draw restore (combine peak other)).WithPriority := by
  refine ⟨withRuns_of_winners seed t r (fun w c => (k w c).peaks) _ _,?_⟩
  intro w c
  apply (k w c).raise
  change score c (peak w c) ≤
    score c (combine base (combine draw (combine restore (combine peak other))) w c)
  unfold combine
  rw [select_score,select_score,select_score,select_score]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))

variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithPriority.priority_paid (a : p.WithPriority)
    (ok : SquareFold.Middle.priorityIndex i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.chosen fit pop (SquareFold.Middle.priority_checked ok)
  have bound := comp.priority_score (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.prior w _) test
  unfold score at bound
  omega

theorem WithPriority.priority_earned (a : p.WithPriority)
    (ok : SquareFold.Middle.afterPriority i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterDepth i with
  | false => exact a.toWithRuns.deep_earned e fit
  | true =>
    apply a.priority_paid _ fit
    simpa [SquareFold.Middle.afterPriority,e] using ok

def AfterPriority (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterPriority i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithPriority.priority_finish (a : p.WithPriority) (r : p.AfterPriority) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterPriority i with
  | false => exact a.priority_earned e fit
  | true => exact r i e w fit g

end Plans

theorem priority_exists :
    ∃ base draw restore peak : Candidate, ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore (combine peak other)).WithPriority := by
  obtain ⟨base,draw,restore,s,t,r,_⟩ := regrouped_exists
  obtain ⟨peak,k⟩ := priority_search
  exact ⟨base,draw,restore,peak,Plans.withPriority_of_winners s t r k⟩

theorem priority_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterPriority i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,g⟩ := priority_exists
  have a := g line base
  exact ⟨_,a.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.priority_earned n b⟩

end SquareFold
