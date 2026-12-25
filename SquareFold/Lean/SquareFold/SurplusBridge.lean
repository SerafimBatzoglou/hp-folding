module

public import SquareFold.OverlapBridge
public import SquareFold.SurplusScore

/-! Use the same restored winner at all selection sizes. No
additional drawing trials are required for the surplus tests. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Plans

structure Budgeted (p : Plans) : Prop extends Corrected p where
  prior : ∀ w c, ∀ h : units (arms w c).2 < units (arms w c).1,
    Prior.Paid (arms_disjoint w c) h (fun _ => Prior.rule (arms_disjoint w c) h)
      (score c (p.middle w c))

theorem budgeted_of_winners {base draw restore : Candidate}
    (seed : Seeded base) (t : PaysWinner draw) (r : Prior.Pays restore)
    (interval : (w : Word) → Fold w) (other : Candidate) :
    (regroup interval base draw restore other).Budgeted :=
  ⟨corrected_of_winners seed t r interval other,all_prior r⟩

variable {p : Plans} {w : Word} {i : Fin 292}

theorem Budgeted.surplus_paid (a : p.Budgeted)
    (ok : SquareFold.Middle.surplusIndex i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨prd⟩,_⟩ := obligation_of_cuts fit (by omega) (cut_of_price (a.prices fit))
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.chosen fit pop (SquareFold.Middle.surplus_checked ok)
  have mat := prd.both ord (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt)
  have flag := Prior.tight_of_paid (Alignment.arm_sides w (entry i).1)
    (arms_disjoint w (entry i).1) (a.prior w (entry i).1)
  have bound := SquareFold.Middle.surplus_score test mat (prd.extra _ _ _) flag
  unfold score at bound
  omega

theorem Budgeted.earned (a : p.Budgeted)
    (ok : SquareFold.Middle.pending i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.profilesLeft i with
  | false => exact a.toCorrected.earned e fit
  | true =>
    apply a.surplus_paid _ fit
    simpa [SquareFold.Middle.pending,e] using ok

def Pending (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.pending i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

theorem Budgeted.finish (a : p.Budgeted) (r : p.Pending) : p.Middle := by
  intro i w fit g
  cases e : SquareFold.Middle.pending i with
  | false => exact a.earned e fit
  | true => exact r i e w fit g

end Plans

theorem budgeted_exists :
    ∃ base draw restore : Candidate, ∀ (interval : (w : Word) → Fold w) (other : Candidate),
      (regroup interval base draw restore other).Budgeted := by
  obtain ⟨base,draw,restore,s,t,r,_⟩ := regrouped_exists
  exact ⟨base,draw,restore,Plans.budgeted_of_winners s t r⟩

theorem budgeted_witness :
    ∃ p : Plans, p.Large ∧ ∀ i, Middle.pending i = false →
      ∀ w, (entry i).1 ≤ cap w →
        (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨base,draw,restore,g⟩ := budgeted_exists
  have a := g line base
  exact ⟨_,a.toCorrected.toRegrouped.toCentered.toBasic.large,fun _ n _ b => a.earned n b⟩

end SquareFold
