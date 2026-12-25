module

public import SquareFold.ArcPlans

/-! Port the strengthened test to a legal plan. This file is
independent of the kernel table for request 76. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterArc (i : Fin 292) :=
  afterSingle i && decide (i ≠ 5)

theorem arc_list :
    ((List.finRange 292).filter afterArc).map Fin.val =
      [0,1,2,3,9,10] := by decide +kernel

theorem afterArc_count :
    ((List.finRange 292).filter afterArc).length = 6 ∧
    ((List.finRange 292).filter fun i => !afterArc i).length = 286 := by decide +kernel

theorem arc_limits : (List.finRange 292).all (fun i =>
    !afterArc i || decide ((entry i).1 ≠ 76)) = true := by decide +kernel

theorem arc_target {i : Fin 292} (eq : (entry i).1 = 76) : afterArc i = false := by
  have h := List.all_eq_true.mp arc_limits i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithArcs.arc_paid (a : p.WithArcs)
    (ok : SquareFold.Middle.ArcScan.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.return_score (reject := SquareFold.Middle.arcCut (entry i).2)
    (Or.inr (Or.inr (Or.inr (arc_extension (a.links.six w _) (a.links.paired w _)
      (a.arcs w _) (a.links.three w _))))) (a.site w _) (a.returned.ranks w _)
    (a.returned.free w _) (a.returned.extra w _) (a.swing w _) ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

end Plans

def CoveredArc (w : Word) : Prop := CoveredSingle w ∨ 76 ≤ budget w ∧ budget w ≤ 78

theorem arc_budget {w : Word} {i : Fin 292}
    (eq : entry i = (request (budget w),target (budget w)))
    (high : 76 ≤ budget w ∧ budget w ≤ 78) : Middle.afterArc i = false := by
  apply Middle.arc_target
  rw [eq]
  rcases (show budget w = 76 ∨ budget w = 77 ∨ budget w = 78 by omega) with e|e|e <;> rw [e] <;> decide

end SquareFold
