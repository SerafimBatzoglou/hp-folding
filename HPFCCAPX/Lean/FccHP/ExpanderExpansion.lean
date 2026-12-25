module

public import FccHP.ExpanderIndicator

/-! A squared contraction factor of one quarter and degree at least
eight give at least one disagreeing port per minority vertex. -/
@[expose] public section
namespace FccHP.Expander
open scoped BigOperators
variable {X I J Y : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype Y]

theorem side (u : X → Bool) :
    ∃ b, (color u b).card = min (color u false).card (color u true).card ∧
      2*(color u b).card ≤ Fintype.card X := by
  have e := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun x => u x = false)
  simp only [Bool.not_eq_false,Finset.card_univ] at e
  change (color u false).card + (color u true).card = _ at e
  by_cases h : (color u false).card ≤ (color u true).card
  · exact ⟨false,by omega,by omega⟩
  exact ⟨true,by omega,by omega⟩

theorem minority_energy [Nonempty X] (u : X → Bool) (b : Bool)
    (h : 2*(color u b).card ≤ Fintype.card X) :
    ((color u b).card:ℚ) ≤ 2*Fintype.card X*energy (centered u b) := by
  have a : 2*((color u b).card:ℚ) ≤ Fintype.card X := by exact_mod_cast h
  have v : energy (centered u b) + (avg (bit u b))^2 = avg (bit u b) :=
    (variance _).trans (bit_energy _ _)
  have t : 0 ≤ avg (bit u b) := (bit_energy u b).symm ▸ nonneg _
  rw [← bit_mean] at a ⊢
  linarith only [mul_le_mul_of_nonneg_right a t,
    congrArg (fun x : ℚ => (Fintype.card X:ℚ)*x) v]

theorem expansion [Nonempty X] {P : Equiv.Perm (X × I)} (h : Contracts P (1/4))
    (d : 8 ≤ Fintype.card I) : Cuts P := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  intro u
  obtain ⟨b,e,t⟩ := side u
  rw [← e]
  have a := (minority_energy u b t).trans
    (mul_le_mul_of_nonneg_left (walk_gap h _ (centered_zero u b)) (by positivity))
  have r : (8:ℚ) ≤ Fintype.card I := by exact_mod_cast d
  apply Nat.cast_le (α := ℚ) |>.mp
  rw [← crossing P u b]
  refine a.trans ?_
  rw [← mul_assoc,show (2:ℚ)*Fintype.card X*4 = (Fintype.card X:ℚ)*8 by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (by positivity)) (nonneg _)

end FccHP.Expander
