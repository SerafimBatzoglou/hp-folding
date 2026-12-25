module

public import SquareFold.ExactMarkBridge
public import SquareFold.CornerAccept

/-! Add 68, 99 and 102 to the tested requests. Budget 67 has
a separate endpoint hypothesis and stays open here. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterCorner (i : Fin 292) :=
  afterExactMark i && decide (i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 291)

theorem corner_list :
    ((List.finRange 292).filter afterCorner).map Fin.val =
      List.range 8 ++ [9,10,11,12,19,290] := by decide +kernel

theorem afterCorner_count :
    ((List.finRange 292).filter afterCorner).length = 14 ∧
    ((List.finRange 292).filter fun i => !afterCorner i).length = 278 := by decide +kernel

theorem corner_cut : (List.finRange 292).all (fun i =>
    !afterCorner i || decide (((entry i).2 ≤ 34 ∨ (entry i).2 = 41) ∧
      (entry i).2 ≠ 30 ∧ (entry i).1 ≠ 68)) = true := by decide +kernel

theorem corner_target {i : Fin 292}
    (big : (entry i).1 = 68 ∨ (entry i).2 = 30 ∨ 42 ≤ (entry i).2 ∨
      (35 ≤ (entry i).2 ∧ (entry i).2 ≤ 40)) :
    afterCorner i = false := by
  have h := List.all_eq_true.mp corner_cut i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithSwing.corner_paid (a : p.WithSwing)
    (ok : SquareFold.Middle.CornerScan.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.swing_score (corners_sound _) (a.swing w _) ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

end Plans

def CoveredCorner (w : Word) : Prop :=
  budget w ≤ 31 ∨ ((68 ≤ budget w ∧ budget w ≤ 69) ∨ (85 ≤ budget w ∧ budget w ≤ 86) ∨ 119 ≤ budget w ∨ (99 ≤ budget w ∧ budget w ≤ 115)) ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterCorner i = false)

theorem covered_corner {w : Word} (h : lo w ≤ 14 ∨ lo w = 42 ∨ (49 ≤ lo w ∧ lo w ≤ 56) ∨ 59 ≤ lo w) : CoveredCorner w := by
  rcases h with tiny|big
  · exact Or.inl (by have := budget_le w; unfold cap at this; split at this <;> omega)
  right
  left
  unfold budget special cap
  split_ifs <;> omega

theorem corner_budget {w : Word} {i : Fin 292}
    (eq : entry i = (request (budget w),target (budget w)))
    (high : (68 ≤ budget w ∧ budget w ≤ 69) ∨ (85 ≤ budget w ∧ budget w ≤ 86) ∨
      119 ≤ budget w ∨ (99 ≤ budget w ∧ budget w ≤ 115)) : Middle.afterCorner i = false := by
  apply Middle.corner_target
  rw [eq]
  rcases high with narrow|rest
  · left
    change request (budget w) = 68
    rcases (show budget w = 68 ∨ budget w = 69 by omega) with e|e <;> rw [e] <;> decide
  right
  dsimp only [target]
  omega

end SquareFold
