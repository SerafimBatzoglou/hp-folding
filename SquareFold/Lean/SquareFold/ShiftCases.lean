module

public import SquareFold.ReturnCases

/-! Port the strengthened test to a legal plan. This file is
independent of the kernel table for request 96. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterShift (i : Fin 292) :=
  afterReturn i && decide (i ≠ 12)

theorem shift_list :
    ((List.finRange 292).filter afterShift).map Fin.val =
      List.range 6 ++ [9,10,290] := by decide +kernel

theorem afterShift_count :
    ((List.finRange 292).filter afterShift).length = 9 ∧
    ((List.finRange 292).filter fun i => !afterShift i).length = 283 := by decide +kernel

theorem shift_limits : (List.finRange 292).all (fun i =>
    !afterShift i || decide ((entry i).2 ≤ 32 ∧
      (entry i).2 ≠ 29 ∧ (entry i).2 ≠ 28 ∧ (entry i).2 ≠ 30 ∧ (entry i).1 ≠ 68)) = true := by decide +kernel

theorem shift_target {i : Fin 292}
    (big : (entry i).1 = 68 ∨ (entry i).2 = 29 ∨ (entry i).2 = 28 ∨ (entry i).2 = 30 ∨ 33 ≤ (entry i).2) :
    afterShift i = false := by
  have h := List.all_eq_true.mp shift_limits i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithReturns.shift_paid (a : p.WithReturns)
    (ok : SquareFold.Middle.ShiftScan.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.return_score (reject := SquareFold.Middle.offsetCuts (entry i).2)
    (Or.inr (Or.inl ⟨rfl,a.returned.shift w _⟩)) (a.site w _) (a.returned.ranks w _)
    (a.returned.free w _) (a.returned.extra w _) (a.swing w _) ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

end Plans

def CoveredShift (w : Word) : Prop :=
  budget w ≤ 31 ∨ ((68 ≤ budget w ∧ budget w ≤ 69) ∨ (79 ≤ budget w ∧ budget w ≤ 86) ∨ 93 ≤ budget w) ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterShift i = false)

theorem covered_shift {w : Word} (h : lo w ≤ 14 ∨ (39 ≤ lo w ∧ lo w ≤ 42) ∨ 46 ≤ lo w) : CoveredShift w := by
  rcases h with tiny|big
  · exact Or.inl (by have := budget_le w; unfold cap at this; split at this <;> omega)
  right
  left
  unfold budget special cap
  split_ifs <;> omega

theorem shift_budget {w : Word} {i : Fin 292}
    (eq : entry i = (request (budget w),target (budget w)))
    (high : (68 ≤ budget w ∧ budget w ≤ 69) ∨ (79 ≤ budget w ∧ budget w ≤ 86) ∨
      93 ≤ budget w) : Middle.afterShift i = false := by
  apply Middle.shift_target
  rw [eq]
  rcases high with narrow|rest
  · left
    change request (budget w) = 68
    rcases (show budget w = 68 ∨ budget w = 69 by omega) with e|e <;> rw [e] <;> decide
  right
  dsimp only [target]
  omega

end SquareFold
