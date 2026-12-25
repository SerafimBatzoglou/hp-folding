module

public import FccHP.TestRecovery

/-! For every original assignment the natural flags achieve the
minimum possible number of failures, exactly the input violation count. -/
@[expose] public section
namespace FccHP.Test
open Clause
variable {v m w : ℕ} {T : System v m w} {i : Fin m} {p : Pattern w} {a : Assignment v}

def terminal (T : System v m w) (a : Assignment v) (i : Fin m) :=
  clause i (input T a i) (.inl true)

theorem exact_loss (T : System v m w) (a : Assignment v) :
    (Clause.failures (build T) (extend T a)).card = (failures T a).card := by
  apply le_antisymm
  · have sub : Clause.failures (build T) (extend T a) ⊆
        (failures T a).image (terminal T a) := by
      intro k bad
      obtain ⟨⟨⟨i,p⟩,s⟩,rfl⟩ := (row m w).surjective k
      by_contra h
      apply (Finset.mem_filter.mp bad).2
      apply respects_if p s
      intro e t
      by_contra u
      apply h
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩,by
        rw [terminal,t,e]
        rfl⟩
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  have r := recovery T (extend T a)
  rwa [restrict_extend] at r

theorem optimal_flags (T : System v m w) (a : Assignment v) (b : Assignment (vars v m w))
    (h : restrict m w b = a) :
    (Clause.failures (build T) (extend T a)).card ≤ (Clause.failures (build T) b).card := by
  rw [exact_loss,← h]
  exact recovery _ _

end FccHP.Test
