module

public import SquareFold.DeepScore
public import SquareFold.DeepTable
public import SquareFold.RunBridge

/-! Apply the strengthened run bound to the same plans. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithRuns.deep_paid (a : p.WithRuns)
    (ok : SquareFold.Middle.deepIndex i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.chosen fit pop (SquareFold.Middle.deep_checked ok)
  have bound := comp.deep_score (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.peaks w _) (a.prior w _) test
  unfold score at bound
  omega

theorem WithRuns.deep_earned (a : p.WithRuns)
    (ok : SquareFold.Middle.afterDepth i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterRuns i with
  | false => exact a.earned e fit
  | true =>
    apply a.deep_paid _ fit
    simpa [SquareFold.Middle.afterDepth,e] using ok

def AfterDepth (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterDepth i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithRuns.deep_finish (a : p.WithRuns) (r : p.AfterDepth) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterDepth i with
  | false => exact a.deep_earned e fit
  | true => exact r i e w fit g

end Plans

theorem depth_witness :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterDepth i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,g⟩ := runs_exist
  have a := g line base
  exact ⟨_,a.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.deep_earned n b⟩

end SquareFold
