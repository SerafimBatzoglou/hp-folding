module

public import CubicHP.StackSymbolBridge

/-! The coordinate split and the exact generator and inverse in the quadratic algebra. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open Tower QuadraticAlgebra
open scoped Tower.Chart
variable {F : Type} [Field F] {n : ℕ} (T : Chart F n)

def pack (enc : F → Tape) (z : T.E) : Tape :=
  (List.ofFn fun i => enc (T.coords z i)).flatten

theorem halves (enc : F → Tape) (h : 0 < n) (z : Next T.x) :
    pack (T.double h) enc z = pack T enc z.re ++ pack T enc z.im := by
  change (List.ofFn fun i => enc (T.combine z i)).flatten = _
  rw [List.ofFn_add,List.flatten_append]
  have l (i : Fin n) : T.combine z (Fin.castAdd n i) = T.coords z.re i := by
    rw [← finSumFinEquiv_apply_left]
    simp only [Chart.combine,Equiv.trans_apply,Equiv.arrowCongr_apply,Function.comp_apply,Equiv.refl_apply,Equiv.symm_apply_apply]
    rfl
  have r (i : Fin n) : T.combine z (Fin.natAdd n i) = T.coords z.im i := by
    rw [← finSumFinEquiv_apply_right]
    simp only [Chart.combine,Equiv.trans_apply,Equiv.arrowCongr_apply,Function.comp_apply,Equiv.refl_apply,Equiv.symm_apply_apply]
    rfl
  unfold pack
  congr 2
  · exact congrArg List.ofFn (funext fun i => congrArg enc (l i))
  · exact congrArg List.ofFn (funext fun i => congrArg enc (r i))

theorem gen (z : Next T.x) :
    root T.x * z = ⟨z.im,z.re+T.x*z.im⟩ := by
  ext <;> simp [root,re_mul,im_mul]

theorem inv (z : Next T.x) :
    (root T.x)⁻¹ * z = ⟨z.im+T.x*z.re,z.re⟩ := by
  apply mul_left_cancel₀ (root_ne T.x)
  rw [mul_inv_cancel_left₀ (root_ne T.x),gen]
  ext <;> simp [add_assoc,CharTwo.add_self_eq_zero]

end CubicHP.Machine.Stack.BinaryTower
