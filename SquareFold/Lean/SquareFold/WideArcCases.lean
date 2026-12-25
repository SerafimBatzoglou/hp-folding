module

public import SquareFold.WideArcPlans

/-! Port the strengthened test to a legal plan. This file is
independent of the kernel table for request 87. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterWideArc (i : Fin 292) :=
  afterArc i && decide (i ≠ 9)

theorem wide_arc_list :
    ((List.finRange 292).filter afterWideArc).map Fin.val =
      [0,1,2,3,10] := by decide +kernel

theorem afterWideArc_count :
    ((List.finRange 292).filter afterWideArc).length = 5 ∧
    ((List.finRange 292).filter fun i => !afterWideArc i).length = 287 := by decide +kernel

theorem wide_arc_limits : (List.finRange 292).all (fun i =>
    !afterWideArc i || decide ((entry i).1 ≠ 87)) = true := by decide +kernel

theorem wide_arc_target {i : Fin 292} (eq : (entry i).1 = 87) : afterWideArc i = false := by
  have h := List.all_eq_true.mp wide_arc_limits i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithWideArcs.wide_arc_paid (a : p.WithWideArcs)
    (ok : SquareFold.Middle.WideArcScan.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.return_score (reject := SquareFold.Middle.wideArcCut (entry i).2)
    (Or.inr (Or.inr (Or.inr (wide_arc_extension (a.links.six w _) (a.links.paired w _)
      (a.wide w _) (a.links.three w _))))) (a.site w _) (a.returned.ranks w _)
    (a.returned.free w _) (a.returned.extra w _) (a.swing w _) ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

end Plans

def CoveredWideArc (w : Word) : Prop := CoveredArc w ∨ 87 ≤ budget w ∧ budget w ≤ 89

theorem wide_arc_budget {w : Word} {i : Fin 292}
    (eq : entry i = (request (budget w),target (budget w)))
    (high : 87 ≤ budget w ∧ budget w ≤ 89) : Middle.afterWideArc i = false := by
  apply Middle.wide_arc_target
  rw [eq]
  rcases (show budget w = 87 ∨ budget w = 88 ∨ budget w = 89 by omega) with e|e|e <;> rw [e] <;> decide

end SquareFold
