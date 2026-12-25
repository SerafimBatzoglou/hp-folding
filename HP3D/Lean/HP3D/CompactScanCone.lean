module

public import HP3D.CompactFlow
public import Mathlib.Analysis.LocallyConvex.Separation

/-! Separate a point from a finite positive cone using just a bounded box of coefficients. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

variable {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev Space (κ : Type) := κ → ℝ

def combine (R : ι → Space κ) : (ι → ℝ) →ₗ[ℝ] Space κ where
  toFun c := ∑ i, c i • R i
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' x y := by simp only [RingHom.id_apply,Pi.smul_apply,smul_sum,smul_smul,smul_eq_mul]

theorem decompose (R : ι → Space κ) (d : Space κ) (mass : Space κ →ₗ[ℝ] ℝ)
    (hm : ∀ i, 1 ≤ mass (R i))
    (test : ∀ f : Space κ →ₗ[ℝ] ℝ, (∀ i, 0 ≤ f (R i)) → 0 ≤ f d) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • R i = d := by
  let L := |mass d|+1
  have hL : 0 < L := by unfold L; positivity
  have t : mass d < L := by unfold L; linarith only [le_abs_self (mass d)]
  let B := Set.Icc (0 : ι → ℝ) (fun _ => L)
  let C := combine R '' B
  suffices d ∈ C by
    obtain ⟨c,h,e⟩ := this
    exact ⟨c,h.1,e⟩
  by_contra hx
  have hc : Convex ℝ C := (convex_Icc _ _).linear_image (combine R)
  have hs : IsClosed C := (isCompact_Icc.image (combine R).continuous_of_finiteDimensional).isClosed
  obtain ⟨g,u,a,b⟩ := geometric_hahn_banach_point_closed hc hs hx
  have h0 : (0 : Space κ) ∈ C := ⟨0,⟨le_rfl,fun _ => hL.le⟩,map_zero _⟩
  have neg := b _ h0
  rw [map_zero] at neg
  have h : 0 ≤ (L • g.toLinearMap - u • mass) d := by
    apply test
    intro i
    have hi : L • R i ∈ C := by
      refine ⟨fun j => if j = i then L else 0,⟨?_,?_⟩,?_⟩
      · intro j
        simp only [Pi.zero_apply]
        split <;> first | exact hL.le | exact le_rfl
      · intro j
        change (if j = i then L else (0:ℝ)) ≤ L
        split <;> first | exact hL.le | exact le_rfl
      change (∑ j, (if j = i then L else (0:ℝ)) • R j) = _
      simp
    have r := b _ hi
    rw [map_smul,smul_eq_mul] at r
    change 0 ≤ L * g (R i) - u * mass (R i)
    linarith only [r,mul_le_mul_of_nonpos_left (hm i) neg.le]
  change 0 ≤ L * g d - u * mass d at h
  linarith only [h,mul_lt_mul_of_pos_left a hL,mul_lt_mul_of_neg_left t neg]

end Scan

end
end HP3D.Profile.Compact
