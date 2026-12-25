module

public import CubicHP.SplitEq

/-! At most half of each variable's copies change in majority
    rounding. Crossing the minority side forces a disagreed equality. -/
@[expose] public section
namespace CubicHP.Clause.Edges
variable {l m e D H : ℕ}
variable (F : Formula l m) (y : Assignment (l*3))

def zeros (v : Fin m) := (fiber F v).filter (fun i => y (index i) = 0)
def round (v : Fin m) : Bit :=
  if 2*(zeros F y v).card ≤ (fiber F v).card then 1 else 0
def minority := Finset.univ.filter (fun i => y (index i) ≠ round F y (F.var i))

theorem half (v : Fin m) :
    2*(minority F y ∩ fiber F v).card ≤ (fiber F v).card := by
  by_cases h : 2*(zeros F y v).card ≤ (fiber F v).card
  · have sub : minority F y ∩ fiber F v ⊆ zeros F y v := by
      intro i m
      obtain ⟨a,b⟩ := Finset.mem_inter.mp m
      have no := (Finset.mem_filter.mp a).2
      rw [(Finset.mem_filter.mp b).2,round,ite_eq_left h] at no
      exact Finset.mem_filter.mpr ⟨b,(by decide : ∀ t : Bit, t ≠ 1 → t = 0) _ no⟩
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card sub)).trans h
  · have sub : minority F y ∩ fiber F v ⊆ fiber F v \ zeros F y v := by
      intro i m
      obtain ⟨a,b⟩ := Finset.mem_inter.mp m
      have no := (Finset.mem_filter.mp a).2
      rw [(Finset.mem_filter.mp b).2,round,ite_eq_right h] at no
      exact Finset.mem_sdiff.mpr ⟨b,fun k => no (Finset.mem_filter.mp k).2⟩
    have le := Finset.card_le_card sub
    rw [Finset.card_sdiff_of_subset (show zeros F y v ⊆ fiber F v from Finset.filter_subset _ _)] at le
    omega

variable {F} {E : Edges F e}
theorem cut_broken : E.cut (minority F y) ⊆ E.broken y := by
  intro j m
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun eq => ?_⟩
  simp [cut,minority,E.same,eq] at m

theorem Expands.changes (h : E.Expands D H) :
    (minority F y).card ≤ H*(failures E.splitFormula y).card :=
  (h.small _ (half F y)).trans (Nat.mul_le_mul_left _
    ((Finset.card_le_card (cut_broken y)).trans (E.mismatch y)))

end CubicHP.Clause.Edges
