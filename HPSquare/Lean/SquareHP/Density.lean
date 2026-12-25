module

public import SquareHP.MatchActive
import Mathlib.Tactic.Linarith

/-! Discrete near-square estimates using only injection of open sites.
    Each strict site stands for its northeast unit face. -/
@[expose] public section
namespace SquareHP.Box
variable (D : Box)

def faces := Finset.Ico D.x0 D.x1 ×ˢ Finset.Ico D.y0 D.y1

theorem core_faces : D.core ⊆ D.faces := by
  intro x h
  have a := D.mem_core.mp h
  unfold Inner at a
  simp only [faces,Finset.mem_product,Finset.mem_Ico]
  omega

theorem count (w : 0 ≤ D.width) (h : 0 ≤ D.height) :
    (D.faces.card : ℤ) = D.width*D.height := by
  unfold width height at *
  rw [faces,Finset.card_product,Nat.cast_mul,Int.card_Ico_of_le _ _ (by omega),
    Int.card_Ico_of_le _ _ (by omega)]

structure Dense (X : Finset Site) (z e : ℤ) : Prop where
  side : 2 ≤ z
  margin : 0 ≤ e
  walk : D.border ≤ 4*z + 2*e
  load : z^2-1 ≤ X.card
  strict : X ⊆ D.core

namespace Dense
variable {D} {X : Finset Site} {z e : ℤ} (a : D.Dense X z e)
include a

theorem size :
    2 ≤ D.width ∧ 2 ≤ D.height ∧ z^2 ≤ D.width*D.height ∧
    2*z ≤ D.width+D.height ∧ D.width+D.height ≤ 2*z+e := by
  have side := a.side
  have load := a.load
  have pos : 0 < X.card := by
    have : (2 : ℤ)^2 ≤ z^2 := pow_le_pow_left₀ (by decide) side _
    omega
  obtain ⟨u,v,b⟩ := D.capacity (Finset.card_pos.mp pos) a.strict
  have area : z^2 ≤ D.width*D.height := by nlinarith
  have walk := a.walk
  unfold border at walk
  refine ⟨by omega,by omega,area,?_,by omega⟩
  by_contra! bad
  have p := mul_self_lt_mul_self (show 0 ≤ D.width+D.height by omega) bad
  nlinarith [sq_nonneg (D.width-D.height)]

theorem errors :
    (D.width-z)^2 ≤ e*D.width ∧ (D.height-z)^2 ≤ e*D.height ∧
    4*(D.width*D.height - X.card) ≤ e*(4*z+e)+4 := by
  obtain ⟨u,v,area,_,spans⟩ := a.size
  have m := mul_self_le_mul_self (show 0 ≤ D.width+D.height by omega) spans
  have cost := a.load
  refine ⟨?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left spans (show 0 ≤ D.width by omega)]
  · nlinarith [mul_le_mul_of_nonneg_left spans (show 0 ≤ D.height by omega)]
  · nlinarith [sq_nonneg (D.width-D.height)]

theorem missing {F : Site → ℤ} (inside : ∀ x ∈ X, F x ≠ 0) :
    4*(((D.faces.filter fun x => F x = 0).card : ℤ)) ≤ e*(4*z+e)+4 := by
  have sub := Finset.Subset.trans a.strict D.core_faces
  have b : X ⊆ D.faces.filter (fun x => ¬ F x = 0) :=
    fun x u => Finset.mem_filter.mpr ⟨sub u,inside x u⟩
  have c := Finset.card_le_card b
  have d : (D.faces.filter fun x => F x = 0).card +
      (D.faces.filter fun x => ¬ F x = 0).card = D.faces.card :=
    Finset.card_filter_add_card_filter_not (s := D.faces) (fun x => F x = 0)
  have := a.errors.2.2
  have t := D.count (by have := a.size; omega) (by have := a.size; omega)
  omega

theorem trim_scale {d : ℤ} (pos : 0 < d) (small : e*(2*z+e) < d^2) :
    z-d < D.width ∧ D.width < z+d ∧ z-d < D.height ∧ D.height < z+d := by
  obtain ⟨u,v,_,_,spans⟩ := a.size
  have w := mul_le_mul_of_nonneg_left (show D.width ≤ 2*z+e by omega) a.margin
  have h := mul_le_mul_of_nonneg_left (show D.height ≤ 2*z+e by omega) a.margin
  obtain ⟨a,b,_⟩ := a.errors
  have aux (x : ℤ) (q : (x-z)^2 < d^2) : z-d < x ∧ x < z+d := by
    constructor
    · by_contra! bad
      have := pow_le_pow_left₀ pos.le (show d ≤ z-x by omega) 2
      nlinarith
    · by_contra! bad
      have := pow_le_pow_left₀ pos.le (show d ≤ x-z by omega) 2
      omega
  have := aux D.width (by omega)
  have := aux D.height (by omega)
  omega

end Dense
end SquareHP.Box
