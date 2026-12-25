module

public import SquareFold.SinglePlans

/-! Port the strengthened test to a legal plan. This file is
independent of the kernel table for request 62. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterSingle (i : Fin 292) :=
  afterLink i && decide (i ≠ 290)

theorem single_list :
    ((List.finRange 292).filter afterSingle).map Fin.val =
      [0,1,2,3,5,9,10] := by decide +kernel

theorem afterSingle_count :
    ((List.finRange 292).filter afterSingle).length = 7 ∧
    ((List.finRange 292).filter fun i => !afterSingle i).length = 285 := by decide +kernel

theorem single_limits : (List.finRange 292).all (fun i =>
    !afterSingle i || decide ((entry i).1 ≠ 62)) = true := by decide +kernel

theorem single_target {i : Fin 292} (eq : (entry i).1 = 62) : afterSingle i = false := by
  have h := List.all_eq_true.mp single_limits i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithSingles.single_paid (a : p.WithSingles)
    (ok : SquareFold.Middle.SingleScan.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.return_score (reject := SquareFold.Middle.singleCut (entry i).2)
    (Or.inr (Or.inr (Or.inr (single_extension (a.links.six w _) (a.links.paired w _)
      (a.shortRanks w _) (a.links.three w _))))) (a.site w _) (a.returned.ranks w _)
    (a.returned.free w _) (a.returned.extra w _) (a.swing w _) ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

end Plans

def CoveredSingle (w : Word) : Prop := CoveredLink w ∨ 62 ≤ budget w ∧ budget w ≤ 63

theorem single_budget {w : Word} {i : Fin 292}
    (eq : entry i = (request (budget w),target (budget w)))
    (high : 62 ≤ budget w ∧ budget w ≤ 63) : Middle.afterSingle i = false := by
  apply Middle.single_target
  rw [eq]
  rcases (show budget w = 62 ∨ budget w = 63 by omega) with e|e <;> rw [e] <;> decide

end SquareFold
