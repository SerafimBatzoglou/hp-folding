module

public import SquareFold.UnequalScore
public import SquareFold.UnequalTable
public import SquareFold.DemandBridge

/-! Apply the strengthened run bound to the same plans. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans

structure WithBoth (p : Plans) : Prop extends WithPriority p where
  both : BothSearch p.middle

variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithBoth.unequal_paid (a : p.WithBoth)
    (ok : SquareFold.Middle.unequalIndex i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.chosen fit pop (SquareFold.Middle.unequal_checked ok)
  have bound := comp.unequal_score (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

theorem WithBoth.unequal_earned (a : p.WithBoth)
    (ok : SquareFold.Middle.afterUnequal i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterDemand i with
  | false => exact a.toWithPriority.demand_earned e fit
  | true =>
    apply a.unequal_paid _ fit
    simpa [SquareFold.Middle.afterUnequal,e] using ok

def AfterUnequal (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterUnequal i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithBoth.unequal_finish (a : p.WithBoth) (r : p.AfterUnequal) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterUnequal i with
  | false => exact a.unequal_earned e fit
  | true => exact r i e w fit g

end Plans

theorem both_exists :
    ∃ base draw restore peak : Candidate, ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore (combine peak other)).WithBoth := by
  obtain ⟨base,draw,restore,peak,g⟩ := common_both
  exact ⟨base,draw,restore,peak,fun i o => ⟨(g i o).1,(g i o).2⟩⟩

theorem unequal_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterUnequal i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,g⟩ := both_exists
  have a := g line base
  exact ⟨_,a.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.unequal_earned n b⟩

def CoveredUnequal (w : Word) : Prop :=
  CoveredPriority w ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterUnequal i = false)

theorem Plans.WithBoth.unequal_competes {p : Plans} (a : p.WithBoth)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredUnequal w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredPriority w
  · exact a.toWithPriority.competes sm w z g
  obtain ⟨mid,i,eq,ok⟩ := h.resolve_left z
  have top : budget w < 261 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  exact payment_suffices mid (by omega) eq (a.unequal_earned ok) g

theorem unequal_words :
    ∃ p : Plans, p.WithBoth ∧ ∀ w, CoveredUnequal w →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → 69 * contacts w q ≤ 200 * contacts w f.pos := by
  obtain ⟨base,draw,restore,peak,g⟩ := both_exists
  let p := regroup (Circle.interval Circle.Search.pick) base draw restore (combine peak base)
  have a : p.WithBoth := g _ _
  refine ⟨p,a,fun w h => ⟨Binary.normalized (p.run w),Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q legalQ
  rw [contacts_score,Binary.preserves]
  change 69 * contacts w (asFold q legalQ).pos ≤ _
  rw [contacts_score]
  exact a.unequal_competes rfl w h (asFold q legalQ)

end SquareFold
