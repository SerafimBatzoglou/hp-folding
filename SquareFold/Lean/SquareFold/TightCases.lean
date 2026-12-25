module

public import SquareFold.TightPlans
public import SquareFold.NinetyCases

/-! The two numerical tests suffice for all middle requests except
61 and 64. The actual geometry has been discharged. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterTight (i : Fin 292) :=
  afterNinety i && decide (i ≠ 3)

theorem tight_list :
    ((List.finRange 292).filter afterTight).map Fin.val =
      [0,1] := by decide +kernel

theorem afterTight_count :
    ((List.finRange 292).filter afterTight).length = 2 ∧
    ((List.finRange 292).filter fun i => !afterTight i).length = 290 := by decide +kernel

theorem tight_limits : (List.finRange 292).all (fun i =>
    !afterTight i || decide ((entry i).1 ≠ 70)) = true := by decide +kernel

theorem tight_target {i : Fin 292} (eq : (entry i).1 = 70) : afterTight i = false := by
  have h := List.all_eq_true.mp tight_limits i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithTightTurns.tight_paid (a : p.WithTightTurns)
    (ok : SquareFold.Middle.TightTurnScan.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.return_score (reject := SquareFold.Middle.tightTurnCut (entry i).2)
    (Or.inr (Or.inr (Or.inr (tight_extension tight_geometry (a.links.six w _) (a.links.paired w _)
      (a.tightTurn w _))))) (a.site w _) (a.returned.ranks w _)
    (a.returned.free w _) (a.returned.extra w _) (a.swing w _) ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

theorem WithTightTurns.tight_earned (a : p.WithTightTurns)
    (large : SquareFold.Middle.TriangleScan.test 10 = true)
    (checked : SquareFold.Middle.TightTurnScan.test 3 = true)
    (ok : SquareFold.Middle.afterTight i = false) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  cases e : SquareFold.Middle.afterNinety i with
  | false => exact a.toWithDozens.ninety_earned large e fit
  | true =>
    apply a.tight_paid _ fit
    have h : i = 3 := by
      simpa only [SquareFold.Middle.afterTight,e,Bool.true_and,decide_eq_false_iff_not,not_not] using ok
    subst i
    exact checked

def AfterTight (p : Plans) : Prop :=
  ∀ i, SquareFold.Middle.afterTight i = true →
    ∀ w, (entry i).1 ≤ cap w →
      (special (entry i).1 → twoEnds w ∧ selected w (entry i).1 = hs w) →
      (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1)

end Plans

def CoveredTight (w : Word) : Prop := CoveredNinety w ∨ 70 ≤ budget w ∧ budget w ≤ 72

theorem tight_budget {w : Word} {i : Fin 292}
    (eq : entry i = (request (budget w),target (budget w)))
    (high : 70 ≤ budget w ∧ budget w ≤ 72) : Middle.afterTight i = false := by
  apply Middle.tight_target
  rw [eq]
  rcases (show budget w = 70 ∨ budget w = 71 ∨ budget w = 72 by omega) with e|e|e <;> rw [e] <;> decide

end SquareFold
