module

public import SquareFold.SlotPlans

/-! Port the strengthened test to a legal plan. This file is
independent of the kernel table for request 116. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterSlot (i : Fin 292) :=
  afterCorner i && decide (i ≠ 19)

theorem slot_list :
    ((List.finRange 292).filter afterSlot).map Fin.val =
      List.range 8 ++ [9,10,11,12,290] := by decide +kernel

theorem afterSlot_count :
    ((List.finRange 292).filter afterSlot).length = 13 ∧
    ((List.finRange 292).filter fun i => !afterSlot i).length = 279 := by decide +kernel

theorem slot_cut : (List.finRange 292).all (fun i =>
    !afterSlot i || decide ((entry i).2 ≤ 34 ∧
      (entry i).2 ≠ 30 ∧ (entry i).1 ≠ 68)) = true := by decide +kernel

theorem slot_target {i : Fin 292}
    (big : (entry i).1 = 68 ∨ (entry i).2 = 30 ∨ 35 ≤ (entry i).2) :
    afterSlot i = false := by
  have h := List.all_eq_true.mp slot_cut i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithSlots.slot_paid (a : p.WithSlots)
    (ok : SquareFold.Middle.SlotScan.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.slot_score (a.slot w _) (a.swing w _) ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

end Plans

def CoveredSlot (w : Word) : Prop :=
  budget w ≤ 31 ∨ ((68 ≤ budget w ∧ budget w ≤ 69) ∨ (85 ≤ budget w ∧ budget w ≤ 86) ∨ 99 ≤ budget w) ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterSlot i = false)

theorem covered_slot {w : Word} (h : lo w ≤ 14 ∨ lo w = 42 ∨ 49 ≤ lo w) : CoveredSlot w := by
  rcases h with tiny|big
  · exact Or.inl (by have := budget_le w; unfold cap at this; split at this <;> omega)
  right
  left
  unfold budget special cap
  split_ifs <;> omega

theorem slot_budget {w : Word} {i : Fin 292}
    (eq : entry i = (request (budget w),target (budget w)))
    (high : (68 ≤ budget w ∧ budget w ≤ 69) ∨ (85 ≤ budget w ∧ budget w ≤ 86) ∨
      99 ≤ budget w) : Middle.afterSlot i = false := by
  apply Middle.slot_target
  rw [eq]
  rcases high with narrow|rest
  · left
    change request (budget w) = 68
    rcases (show budget w = 68 ∨ budget w = 69 by omega) with e|e <;> rw [e] <;> decide
  right
  dsimp only [target]
  omega

end SquareFold
