module

public import FccHP.TestCompleteness

/-! Read only the original bits of any assignment. Every failed test
forces a private failed clause in the chain for the actual input pattern. -/
@[expose] public section
namespace FccHP.Test
open Clause
variable {v m w : ℕ} {T : System v m w} {i : Fin m} {p : Pattern w} {a : Assignment v}

variable {b : Assignment (vars v m w)}

theorem propagate {p : Pattern w} (hit : input T (restrict m w b) i = p)
    (ok : ∀ s, Good (build T) b (clause i p s)) (j : Fin (w+1)) :
    b (flag v i p j) = true := by
  induction j using Fin.induction with
  | zero => exact start.mp (ok _)
  | succ j ih =>
    have t := (step j).mp (ok _)
    simpa [ih,hit] using t

theorem passed (ok : ∀ p s, Good (build T) b (clause i p s)) :
    Pass T (restrict m w b) i := by
  let p := input T (restrict m w b) i
  have t := finish.mp (ok p (.inl true))
  exact t.resolve_right (by rw [propagate (T := T) rfl (ok p)]; decide)

def owner (k : Fin (length m w)) := ((row m w).symm k).1.1

theorem owner_clause (i : Fin m) (p : Pattern w) (s : Step w) :
    owner (m := m) (w := w) (clause i p s) = i := by simp [owner,clause]

theorem recovery (T : System v m w) (b : Assignment (vars v m w)) :
    (failures T (restrict m w b)).card ≤ (Clause.failures (build T) b).card := by
  have sub : failures T (restrict m w b) ⊆
      (Clause.failures (build T) b).image (owner (m := m) (w := w)) := by
    intro i t
    by_contra h
    apply (Finset.mem_filter.mp t).2
    apply passed
    intro p s
    by_contra e
    exact h (Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,owner_clause i p s⟩)
  exact (Finset.card_le_card sub).trans Finset.card_image_le

end FccHP.Test
