module

public import SquareFold.DrawingMask

/-! All even options at vertical interfaces, plus the high odd
change. No assumption that an advance of nominal size four or
larger has its nominal physical length. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (point)

namespace Request
variable {D E U g : ℕ} {d e r R v : ℤ} {M : ℤ → Prop}

theorem vertical_even (h : Request D E U d e r R M) (ed : D%2=0)
    (option : (g,v) ∈ Replay.even 6 D E U) : Produces 6 g d (e+r) R M v := by
  have sz := h.sizes
  have dl := h.xSize.lower
  have ec := h.xSize.parity
  have room := h.room
  have pd := h.dx
  simp only [Replay.even,show (6:ℕ) ≠ 7 by decide,↓reduceIte] at option
  by_cases a : D=2
  · rw [ite_eq_left a] at option
    split at option
    · simp only [List.mem_singleton,Prod.mk.injEq] at option
      obtain ⟨rfl,rfl⟩ := option
      have goal := share_pays (M := M) (R := R) (by omega) h.oldY
        (by rw [show (2:ℤ)=d by omega]; exact h.x)
        (by rw [show (2:ℤ)=e by omega]; exact h.y)
      rw [show d=2 by omega,show e+r=2 by omega]
      exact pair_route goal
    simp at option
  rw [ite_eq_right a] at option
  have q := rise_route (d := d) (e := e) (by omega) (by omega) (by omega) (by omega)
    (by omega) h.x h.y
  split at option
  · split at option
    · simp only [List.mem_singleton,Prod.mk.injEq] at option
      obtain ⟨rfl,rfl⟩ := option
      apply h.finish q
      · unfold flat; split <;> decide
      · unfold west; split <;> decide
      · intro ne
        rw [ite_eq_left (by omega)]
        unfold east
        decide
      omega
    simp at option
  simp only [List.mem_singleton,Prod.mk.injEq] at option
  obtain ⟨rfl,rfl⟩ := option
  rw [show e+r=e by omega]
  apply single_route
  apply q.trim
  left
  unfold flat west east
  split_ifs <;> omega

theorem high_change (h : Request D E U d e r R M) (od : D%2=1) (he : 5 ≤ E) :
    Produces 7 (if U=0 then 3 else 6) d (e+r) R M (if U=0 then 2 else 4) := by
  have sz := h.sizes
  have := h.ySize.lower
  have := h.xSize.parity
  have := h.room
  have q := Route.basic (highSwitch (d := d) (e := e) (by omega) (by omega)
    (by omega) (by omega)) (by unfold valid; decide) (by unfold valid; decide)
    (Or.inl (by omega)) (by omega) h.x h.y
  split
  · rw [show e+r=e by omega]
    exact single_route q
  exact h.finish q (by unfold flat; decide) (by unfold west; decide)
    (by intro; unfold east; decide) ‹_›

end Request
end SquareFold.Drawing
