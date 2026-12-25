module

public import SquareFold.WideArcCases
public import SquareFold.TriangleExtension

/-! Port the strengthened test to a legal plan. This file is
independent of the kernel table for request 90. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterTriangle (i : Fin 292) :=
  afterWideArc i && decide (i ≠ 10)

theorem triangle_list :
    ((List.finRange 292).filter afterTriangle).map Fin.val =
      [0,1,2,3] := by decide +kernel

theorem afterTriangle_count :
    ((List.finRange 292).filter afterTriangle).length = 4 ∧
    ((List.finRange 292).filter fun i => !afterTriangle i).length = 288 := by decide +kernel

theorem triangle_limits : (List.finRange 292).all (fun i =>
    !afterTriangle i || decide ((entry i).1 ≠ 90)) = true := by decide +kernel

theorem triangle_target {i : Fin 292} (eq : (entry i).1 = 90) : afterTriangle i = false := by
  have h := List.all_eq_true.mp triangle_limits i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithWideArcs.triangle_paid (a : p.WithWideArcs)
    (ok : SquareFold.Middle.TriangleScan.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.return_score (reject := SquareFold.Middle.triangleCut (entry i).2)
    (Or.inr (Or.inr (Or.inr (triangle_extension (a.links.six w _) (a.links.paired w _)
      (a.wide w _))))) (a.site w _) (a.returned.ranks w _)
    (a.returned.free w _) (a.returned.extra w _) (a.swing w _) ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

end Plans

def CoveredTriangle (w : Word) : Prop := CoveredWideArc w ∨ 90 ≤ budget w ∧ budget w ≤ 92

theorem triangle_budget {w : Word} {i : Fin 292}
    (eq : entry i = (request (budget w),target (budget w)))
    (high : 90 ≤ budget w ∧ budget w ≤ 92) : Middle.afterTriangle i = false := by
  apply Middle.triangle_target
  rw [eq]
  rcases (show budget w = 90 ∨ budget w = 91 ∨ budget w = 92 by omega) with e|e|e <;> rw [e] <;> decide

end SquareFold
