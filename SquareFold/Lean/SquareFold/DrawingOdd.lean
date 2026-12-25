module

public import SquareFold.DrawingSplit

/-! All odd entries in the table. The flat height-one square
issues two same-arm claims as well as its new rung. -/
@[expose] public section
namespace SquareFold.Drawing.Request
open SquareHP Rung
open Rung.Layer (point)

variable {D E U f g : ℕ} {d e r R v : ℤ} {M : ℤ → Prop}

theorem square (h : Request D E U d e r R M) (od : D%2=1) (z : U=0) :
    Produces 3 0 d (e+r) R M 6 := by
  have := h.sizes
  have := h.xSize.parity
  have := h.room
  rw [show e+r=e by omega]
  let p := pair (short d (by omega) (by omega)) (short e (by omega) (by omega))
  have q := p.pays_switch (n := R+1) (by omega) (by omega) h.oldX h.oldY h.x h.y
  rw [show point d=1 by unfold point; split <;> omega,
      show point e=1 by unfold point; split <;> omega] at q
  exact ⟨2,rfl,via p (by unfold flat; decide) (by unfold flat; decide)
    (by intro; decide) (by intro; decide) (by unfold west; omega)
    (by unfold east; omega) (by omega) q⟩

theorem flat_odd (h : Request D E U d e r R M) (hf : flat f) (od : D%2=1)
    (option : (g,v) ∈ Replay.odd f D E U) : Produces f g d (e+r) R M v := by
  have := h.sizes
  have := h.xSize.parity
  have := h.room
  have := h.parity
  have q := tall_route (h := 3) hf (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega) h.x h.y
  rw [Replay.odd,ite_eq_left (show f < 4 from hf)] at option
  split at option
  · rcases List.mem_append.mp option with s|s
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
      rw [show e+r=e by omega]
      exact single_route q
    split at s
    · subst f
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
      exact h.square od ‹_›
    simp at s
  rcases List.mem_append.mp option with s|s
  · rcases List.mem_append.mp s with t|t
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp t)
      exact h.finish q (by unfold flat; decide) (by decide) (by intro; decide) ‹_›
    split at t
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp t)
      exact h.partners hf (by omega) ‹_› (by omega)
    simp at t
  split at s
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
    exact h.side_change hf ‹2 ≤ f› od ‹_›
  simp at s

theorem odd (h : Request D E U d e r R M) (od : D%2=1)
    (option : (g,v) ∈ Replay.odd f D E U) : Produces f g d (e+r) R M v := by
  by_cases a : f < 4
  · exact h.flat_odd a od option
  rw [Replay.odd,ite_eq_right a] at option
  split at option
  · subst f
    rcases List.mem_append.mp option with s|s
    · split at s
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
        exact h.low_change od ‹_›
      simp at s
    split at s
    · have q := h.high_change od ‹_›
      split at s <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
      · simpa only [‹U=0›,↓reduceIte] using q
      simpa only [‹¬ U=0›,↓reduceIte] using q
    simp at s
  simp at option

theorem unsigned (h : Request D E U d e r R M) (hf : valid f)
    (option : (g,v) ∈ (if D%2=0 then Replay.even f D E U else Replay.odd f D E U)) :
    Produces f g d (e+r) R M v := by
  split at option
  · exact h.even hf ‹_› option
  exact h.odd (by omega) option

end SquareFold.Drawing.Request
