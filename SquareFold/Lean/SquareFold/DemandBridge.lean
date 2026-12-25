module

public import SquareFold.DemandScore
public import SquareFold.DemandTable
public import SquareFold.PriorityRanges

/-! Apply the strengthened run bound to the same plans. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithPriority.demand_paid (a : p.WithPriority)
    (ok : SquareFold.Middle.demandIndex i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.chosen fit pop (SquareFold.Middle.demand_checked ok)
  have bound := comp.demand_score (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

theorem WithPriority.demand_earned (a : p.WithPriority)
    (ok : SquareFold.Middle.afterDemand i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterPriority i with
  | false => exact a.priority_earned e fit
  | true =>
    apply a.demand_paid _ fit
    simpa [SquareFold.Middle.afterDemand,e] using ok

def AfterDemand (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterDemand i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithPriority.demand_finish (a : p.WithPriority) (r : p.AfterDemand) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterDemand i with
  | false => exact a.demand_earned e fit
  | true => exact r i e w fit g

end Plans

theorem demand_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterDemand i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,g⟩ := priority_exists
  have a := g line base
  exact ⟨_,a.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.demand_earned n b⟩

def CoveredDemand (w : Word) : Prop :=
  CoveredPriority w ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterDemand i = false)

theorem Plans.WithPriority.demand_competes {p : Plans} (a : p.WithPriority)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredDemand w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredPriority w
  · exact a.competes sm w z g
  obtain ⟨mid,i,eq,ok⟩ := h.resolve_left z
  have top : budget w < 261 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  exact payment_suffices mid (by omega) eq (a.demand_earned ok) g

theorem demand_words :
    ∃ p : Plans, p.WithPriority ∧ ∀ w, CoveredDemand w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,g⟩ := priority_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak base)
  have a : p.WithPriority := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.demand_competes rfl w h (asFold q legalQ)

end SquareFold
