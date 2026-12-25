module

public import SquareFold.DozenPlans

/-! Port the strengthened test to a legal plan. This file is
independent of the kernel table for request 67. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterDozen (i : Fin 292) :=
  afterWideArc i && decide (i ≠ 2)

theorem dozen_list :
    ((List.finRange 292).filter afterDozen).map Fin.val =
      [0,1,3,10] := by decide +kernel

theorem afterDozen_count :
    ((List.finRange 292).filter afterDozen).length = 4 ∧
    ((List.finRange 292).filter fun i => !afterDozen i).length = 288 := by decide +kernel

theorem dozen_limits : (List.finRange 292).all (fun i =>
    !afterDozen i || decide ((entry i).1 ≠ 67)) = true := by decide +kernel

theorem dozen_target {i : Fin 292} (eq : (entry i).1 = 67) : afterDozen i = false := by
  have h := List.all_eq_true.mp dozen_limits i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithDozens.dozen_paid (a : p.WithDozens)
    (ok : SquareFold.Middle.DozenScan.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.return_score (reject := SquareFold.Middle.dozenCut (entry i).2)
    (Or.inr (Or.inr (Or.inr (dozen_extension (a.links.six w _) (a.links.paired w _)
      (a.dozen w _))))) (a.site w _) (a.returned.ranks w _)
    (a.returned.free w _) (a.returned.extra w _) (a.swing w _) ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

end Plans

def CoveredDozen (w : Word) : Prop := CoveredWideArc w ∨ budget w = 67

theorem dozen_budget {w : Word} {i : Fin 292}
    (eq : entry i = (request (budget w),target (budget w)))
    (high : budget w = 67) : Middle.afterDozen i = false := by
  apply Middle.dozen_target
  rw [eq]
  rw [high]
  decide

end SquareFold
