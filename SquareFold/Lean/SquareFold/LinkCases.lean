module

public import SquareFold.LinkPlans

/-! Port the strengthened test to a legal plan. This file is
independent of the kernel table for request 73. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

namespace Middle

def afterLink (i : Fin 292) :=
  afterShift i && decide (i ≠ 4)

theorem link_list :
    ((List.finRange 292).filter afterLink).map Fin.val =
      [0,1,2,3,5,9,10,290] := by decide +kernel

theorem afterLink_count :
    ((List.finRange 292).filter afterLink).length = 8 ∧
    ((List.finRange 292).filter fun i => !afterLink i).length = 284 := by decide +kernel

theorem link_limits : (List.finRange 292).all (fun i =>
    !afterLink i || decide ((entry i).2 ≠ 26)) = true := by decide +kernel

theorem link_target {i : Fin 292} (eq : (entry i).2 = 26) : afterLink i = false := by
  have h := List.all_eq_true.mp link_limits i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end Middle

namespace Plans
variable {p : Plans} {w : Word} {i : Fin 292}

theorem WithLinks.link_paid (a : p.WithLinks)
    (ok : SquareFold.Middle.LinkScan.test i = true) (fit : (entry i).1 ≤ cap w) :
    (entry i).2 ≤ paid (p.middle w (entry i).1) (selected w (entry i).1) := by
  obtain ⟨lo,hi⟩ := SquareFold.Middle.entry_bounds i
  obtain ⟨⟨comp⟩,_⟩ := cut_of_price (a.prices fit)
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have test := SquareFold.Middle.Scan.chosen fit pop ok
  have bound := comp.return_score (reject := SquareFold.Middle.linked (entry i).2)
    (Or.inr (Or.inr (Or.inl ⟨rfl,a.links.six w _,a.links.paired w _,a.links.smallRanks w _,a.links.three w _⟩)))
    (a.site w _) (a.returned.ranks w _)
    (a.returned.free w _) (a.returned.extra w _) (a.swing w _) ⟨a.mass w _,a.blocks w _⟩
    (arms_disjoint w _) (Alignment.arm_sides w _) ord
    (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt) (by unfold score; omega)
    (a.priority w _) (a.both w _) (a.actual w _) (a.prior w _) test
  unfold score at bound
  omega

end Plans

def CoveredLink (w : Word) : Prop := CoveredShift w ∨ 73 ≤ budget w ∧ budget w ≤ 75

theorem covered_link {w : Word}
    (h : lo w ≤ 14 ∨ lo w = 36 ∨ (39 ≤ lo w ∧ lo w ≤ 42) ∨ 46 ≤ lo w) : CoveredLink w := by
  by_cases eq : lo w = 36
  · right
    unfold budget special cap
    split_ifs <;> omega
  exact Or.inl (covered_shift (by omega))

theorem link_budget {w : Word} {i : Fin 292}
    (eq : entry i = (request (budget w),target (budget w)))
    (high : 73 ≤ budget w ∧ budget w ≤ 75) : Middle.afterLink i = false := by
  apply Middle.link_target
  rw [eq]
  dsimp only [target]
  omega

end SquareFold
