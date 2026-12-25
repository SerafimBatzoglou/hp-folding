module

public import SquareFold.DemandBridge

/-! Check the exact remaining request lists and expose an unconditional
rounded guarantee on the two uniform ranges. -/
@[expose] public section
namespace SquareFold
open SquareHP

namespace Circle.Search

def shortList : List ℕ := [14,16,17,18,20,21,22,24,25,26]

theorem short_list :
    ((List.range 27).filter fun n => decide (14 ≤ n ∧ rungTarget (n-1) < rungTarget n)) =
      shortList := by decide +kernel

theorem short_iff : Later 14 ↔ ∀ n ∈ shortList, Covered n := by
  rw [← short_list]
  constructor
  · intro l n i
    obtain ⟨m,e⟩ := List.mem_filter.mp i
    have := List.mem_range.mp m
    obtain ⟨a,b⟩ := of_decide_eq_true e
    exact l n a (by omega) b
  intro h n a b c
  exact h n (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨a,c⟩⟩)

end Circle.Search

namespace Middle

def demandList : List ℕ :=
  List.range 37 ++ [39,40,41,42,43,45,49,50,52,58,59,68,290,291]

theorem demand_list :
    ((List.finRange 292).filter afterDemand).map Fin.val = demandList := by decide +kernel

theorem demand_iff (i : Fin 292) : afterDemand i = true ↔ i.val ∈ demandList := by
  rw [← demand_list,List.mem_map]
  exact ⟨fun h => ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,h⟩,rfl⟩,
    fun ⟨j,m,e⟩ => (Fin.ext e : j = i) ▸ (List.mem_filter.mp m).2⟩

end Middle

theorem demand_parities :
    ∃ p : Plans, p.WithPriority ∧ ∀ w, (lo w ≤ 14 ∨ 130 ≤ lo w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos := by
  obtain ⟨p,a,b⟩ := demand_words
  refine ⟨p,a,fun w h => ?_⟩
  obtain ⟨f,e,l,k⟩ := b w (Or.inl (covered_130 h))
  let g := (best_exists w).choose
  have z := k g.pos (walk_ok g)
  rw [contacts_score] at z
  change 69 * optimum w ≤ _ at z
  exact ⟨f,e,l,by omega⟩

end SquareFold
