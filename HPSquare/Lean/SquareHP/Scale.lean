module

public import SquareHP.CodeSlots
public import SquareHP.Widths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Parameter checks for the numbered marks on all three lists. -/
@[expose] public section
namespace SquareHP.Rails.Size
variable (s : Size)

def ordinaryMass : ℤ := (s.largest : ℤ)*118
def scaleW : ℤ := 10000*s.ordinaryMass*((s.groups : ℤ)+1)^2

theorem enough_groups : 4 ≤ s.groups := by
  have := s.pos
  have := s.enough
  unfold groups
  omega

theorem mass_pos : 1 ≤ s.ordinaryMass := by
  have := s.lower
  unfold ordinaryMass largest guards anchor
  omega

theorem scale_margin : 1000*(4+2*s.ordinaryMass) < 243*s.scaleW := by
  have a := s.mass_pos
  have b : (1 : ℤ) ≤ ((s.groups : ℤ)+1)^2 := by
    nlinarith [show (0 : ℤ) ≤ (s.groups : ℤ) by omega]
  have m := mul_le_mul_of_nonneg_left b (show 0 ≤ s.ordinaryMass by omega)
  unfold scaleW
  linarith

theorem quarter : s.scaleW / 4 = 2500*s.ordinaryMass*((s.groups : ℤ)+1)^2 := by
  have e : s.scaleW = 4*(2500*s.ordinaryMass*((s.groups : ℤ)+1)^2) := by unfold scaleW; ring
  omega

def codeWidth (u : ℤ) := Code.width (s.scaleW / 4) (10*s.ordinaryMass) u

theorem width_bounds {u : ℤ} (lo : -(((s.groups : ℤ)+1)^2) ≤ u)
    (hi : u ≤ ((s.groups : ℤ)+1)^2) :
    249*s.scaleW ≤ 1000*s.codeWidth u ∧ 1000*s.codeWidth u ≤ 251*s.scaleW ∧
    3 ≤ s.codeWidth u := by
  have pos := s.mass_pos
  have a := mul_le_mul_of_nonneg_left lo (show 0 ≤ s.ordinaryMass by omega)
  have b := mul_le_mul_of_nonneg_left hi (show 0 ≤ s.ordinaryMass by omega)
  have c := s.scale_margin
  rw [codeWidth,Code.width,s.quarter]
  unfold scaleW at *
  constructor
  · linarith
  constructor <;> linarith

theorem code_bounds {l j : ℕ} (a : j ≤ s.countF l) {u : ℤ}
    (choice : u = (j:ℤ)+1 ∨ u = -((j:ℤ)+1) ∨ u = ((j:ℤ)+1)^2 ∨ u = -(((j:ℤ)+1)^2)) :
    249*s.scaleW ≤ 1000*s.codeWidth u ∧ 1000*s.codeWidth u ≤ 251*s.scaleW ∧
    3 ≤ s.codeWidth u := by
  have p := s.enough_groups
  have up : (j : ℤ) ≤ s.groups := by unfold countF at a; split at a <;> omega
  have nonneg : (0 : ℤ) ≤ j := by omega
  have small : (j:ℤ)+1 ≤ ((j:ℤ)+1)^2 := by nlinarith
  have big : ((j:ℤ)+1)^2 ≤ ((s.groups : ℤ)+1)^2 := by
    exact pow_le_pow_left₀ (by omega) (by omega) _
  apply s.width_bounds <;> omega

end SquareHP.Rails.Size
