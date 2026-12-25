module

public import SquareFold.DrawingSide

/-! Every successful even entry is a physical drawing. This checks
the option list itself, including output masks and the stated gain. -/
@[expose] public section
namespace SquareFold.Drawing.Request

variable {D E U f g : ℕ} {d e r R v : ℤ} {M : ℤ → Prop}

theorem turn_allowed (h : Request D E U d e r R M) (hf : flat f) (ed : D%2=0)
    (nz : U ≠ 0) (ok : (D ≥ 4 ∧ E ≥ 4) ∨ (D=2 ∧ (min E U=2 ∨ f=2 ∨ f=3))) :
    Produces f 6 d (e+r) R M 4 := by
  have q := h.rise hf ed
  have := h.sizes
  split at q
  · exact h.finish q (by unfold flat; decide) (by decide) (by intro; decide) nz
  obtain ⟨a,b,c⟩ := risen_bits hf D E
  exact h.finish q a (b.mpr (Or.inr (by omega)))
    (fun _ => c.mpr (by unfold east; omega)) nz

theorem flat_even (h : Request D E U d e r R M) (hf : flat f) (ed : D%2=0)
    (option : (g,v) ∈ Replay.even f D E U) : Produces f g d (e+r) R M v := by
  have small := hf
  unfold flat at small
  rw [Replay.even,ite_eq_right (by omega : f ≠ 7),ite_eq_right (by omega : f ≠ 6)] at option
  split at option
  · rcases List.mem_append.mp option with s|s
    · split at s
      · rename_i ok
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
        exact h.partners hf ok.1 ‹U ≠ 0› (by omega)
      simp at s
    split at s
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
      exact h.turn_allowed hf ed ‹_› ‹_›
    simp at s
  have := h.sizes
  have := h.xSize.parity
  have := h.room
  rw [show e+r=e by omega]
  rcases List.mem_append.mp option with s|s
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
    exact single_route (h.rise hf ed)
  split at s
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
    exact slide (E := E) hf (by omega) (by omega) (by omega) (by omega)
      (by unfold west; omega) (by unfold east; omega) (by omega) (by omega) h.oldY h.x h.y
  simp at s

theorem even (h : Request D E U d e r R M) (hf : valid f) (ed : D%2=0)
    (option : (g,v) ∈ Replay.even f D E U) : Produces f g d (e+r) R M v := by
  rcases hf with a|rfl|rfl
  · exact h.flat_even a ed option
  · exact h.vertical_even ed option
  simp [Replay.even] at option

end SquareFold.Drawing.Request
