module

public import SquareFold.TrimTable
public import SquareFold.PairedBridge

/-! Preserve the witnesses while extending the accepted middle requests. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithBoth.charge_paid (a : p.WithBoth)
    {reject : SquareFold.Middle.ChargeTest} (sound : SquareFold.Middle.SoundCharge reject)
    (ok : SquareFold.Middle.Scan.both (SquareFold.Middle.chargeTest reject) i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.charge_score sound (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

theorem WithBoth.trim_earned (a : p.WithBoth)
    (ok : SquareFold.Middle.afterTrim i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterPaired i with
  | false => exact a.paired_earned e fit
  | true =>
    have h : i = 40 := by simpa [SquareFold.Middle.afterTrim,e] using ok
    subst i
    exact a.charge_paid SquareFold.Middle.trim_sound SquareFold.Middle.trim_table fit

def AfterTrim (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterTrim i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem WithBoth.trim_finish (a : p.WithBoth) (r : p.AfterTrim) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.afterTrim i with
  | false => exact a.trim_earned e fit
  | true => exact r i e w fit g

end Plans

theorem trim_plans :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.afterTrim i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,peak,g⟩ := both_exists
  have a := g line base
  exact ⟨_,a.toWithPriority.toWithRuns.toBudgeted.toCorrected.toRegrouped.toCentered.toBasic.large,
    fun _ n _ b => a.trim_earned n b⟩

def CoveredTrim (w : Word) : Prop :=
  CoveredPaired w ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterTrim i = false)

theorem Plans.WithBoth.trim_competes {p : Plans} (a : p.WithBoth)
    (sm : p.small = smallSearch (Circle.interval Circle.Search.pick))
    (w : Word) (h : CoveredTrim w) (g : Fold w) :
    69*g.score ≤ 200*(p.run w).score := by
  by_cases z : CoveredPaired w
  · exact a.paired_competes sm w z g
  obtain ⟨mid,i,eq,ok⟩ := h.resolve_left z
  have top : budget w < 183 := lt_of_not_ge fun u => z (Or.inr (Or.inl u))
  exact payment_suffices mid (by omega) eq (a.trim_earned ok) g

theorem trim_words :
    ∃ p : Plans, p.WithBoth ∧ ∀ w, CoveredTrim w →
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
  exact a.trim_competes rfl w h (asFold q legalQ)

end SquareFold
