module

public import SquareFold.SitePlans

/-! Port the strengthened test to a legal plan. This file is
independent of the kernel table for request 79. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterSite (i : Fin 292) :=
  afterSlot i && decide (i ≠ 6)

theorem site_list :
    ((List.finRange 292).filter afterSite).map Fin.val =
      List.range 6 ++ [7,9,10,11,12,290] := by decide +kernel

theorem afterSite_count :
    ((List.finRange 292).filter afterSite).length = 12 ∧
    ((List.finRange 292).filter fun i => !afterSite i).length = 280 := by decide +kernel

theorem site_cut : (List.finRange 292).all (fun i =>
    !afterSite i || decide ((entry i).2 ≤ 34 ∧
      (entry i).2 ≠ 28 ∧ (entry i).2 ≠ 30 ∧ (entry i).1 ≠ 68)) = true := by decide +kernel

theorem site_target {i : Fin 292}
    (big : (entry i).1 = 68 ∨ (entry i).2 = 28 ∨ (entry i).2 = 30 ∨ 35 ≤ (entry i).2) :
    afterSite i = false := by
  have h := List.all_eq_true.mp site_cut i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithSites.site_paid (a : p.WithSites)
    (ok : SquareFold.Middle.SiteScan.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.site_score (a.site w _) (a.swing w _) ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

end Plans

def CoveredSite (w : Word) : Prop :=
  budget w ≤ 31 ∨ ((68 ≤ budget w ∧ budget w ≤ 69) ∨ (79 ≤ budget w ∧ budget w ≤ 81) ∨ (85 ≤ budget w ∧ budget w ≤ 86) ∨ 99 ≤ budget w) ∨
    (61 ≤ budget w ∧ ∃ i, entry i = (request (budget w),target (budget w)) ∧
      Middle.afterSite i = false)

theorem covered_site {w : Word} (h : lo w ≤ 14 ∨ lo w = 39 ∨ lo w = 42 ∨ 49 ≤ lo w) : CoveredSite w := by
  rcases h with tiny|big
  · exact Or.inl (by have := budget_le w; unfold cap at this; split at this <;> omega)
  right
  left
  unfold budget special cap
  split_ifs <;> omega

theorem site_budget {w : Word} {i : Fin 292}
    (eq : entry i = (request (budget w),target (budget w)))
    (high : (68 ≤ budget w ∧ budget w ≤ 69) ∨ (79 ≤ budget w ∧ budget w ≤ 81) ∨ (85 ≤ budget w ∧ budget w ≤ 86) ∨
      99 ≤ budget w) : Middle.afterSite i = false := by
  apply Middle.site_target
  rw [eq]
  rcases high with narrow|rest
  · left
    change request (budget w) = 68
    rcases (show budget w = 68 ∨ budget w = 69 by omega) with e|e <;> rw [e] <;> decide
  right
  dsimp only [target]
  omega

end SquareFold
