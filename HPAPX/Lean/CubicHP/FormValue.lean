module

public import CubicHP.DoubleForm
import Mathlib.Tactic.Ring.Basic

/-! Recover the represented element by evaluating at the new root.
    The rescaling in adjust compensates for the homogeneous substitution. -/
@[expose] public section
namespace CubicHP.Tower
open Polynomial
variable {F : Type} [Field F]

namespace Chart
variable {n : ℕ} (T : Chart F n)

theorem relation {R : Type} [Field R] (φ : Next T.x →+* R) (r : R) :
    (r * φ (root T.x))^2 + r^2 =
      (r * φ (root T.x) * r) * (φ.comp (algebraMap _ _)) T.x := by
  have e : φ (root T.x)^2 + 1 =
      φ (algebraMap T.E (Next T.x) T.x) * φ (root T.x) := by
    have := char_next T.x
    rw [← map_pow,← map_one φ,← map_add,square,add_right_comm,CharTwo.add_self_eq_zero,zero_add,
      map_mul]
  rw [mul_pow,show r^2 * φ (root T.x)^2 + r^2 = r^2 * (φ (root T.x)^2 + 1) by ring,
    e,RingHom.comp_apply]
  ring

theorem recompose (v : Next T.x) :
    algebraMap T.E (Next T.x) v.re + root T.x * algebraMap T.E (Next T.x) v.im = v := by
  rw [mul_comm (root T.x),← Algebra.smul_def,root,← QuadraticAlgebra.mk_eq_add_smul_omega]

theorem twice_value (pos : 0 < n) {R : Type} [Field R] (φ : Next T.x →+* R) (z : Next T.x) (r : R) :
    T.twice (φ.comp ((algebraMap T.E (Next T.x)).comp T.embed)) z (r * φ (root T.x)) r =
      r^(n+n-1) * φ z := by
  let ψ := φ.comp (algebraMap T.E (Next T.x))
  change T.twice (ψ.comp T.embed) z _ _ = _
  simp only [twice,T.relation φ]
  rw [T.value ψ,T.value ψ]
  have eq := congrArg φ (T.recompose (T.adjust z))
  rw [map_add,map_mul] at eq
  let x := φ (root T.x)
  have e : x^(n-1) * φ (T.adjust z) = φ z := by
    rw [adjust,map_div₀,map_pow]
    exact mul_div_cancel₀ _ (pow_ne_zero _ ((map_ne_zero_iff φ φ.injective).mpr (root_ne _)))
  rw [show n+n-1 = ((n-1)+(n-1))+1 by omega,pow_succ,pow_add]
  calc
    _ = (r^(n-1)*r^(n-1)*r) * (x^(n-1) * (ψ (T.adjust z).re + x * ψ (T.adjust z).im)) := by
      dsimp only [x]
      simp only [mul_pow]
      ring
    _ = _ := by rw [show ψ (T.adjust z).re + x * ψ (T.adjust z).im = φ (T.adjust z) from eq,e]

def double (pos : 0 < n) : Chart F (n+n) where
  E := Next T.x
  fld := inferInstance
  char := char_next _
  dec := inferInstance
  embed := (algebraMap T.E (Next T.x)).comp T.embed
  x := root T.x
  ok := good_next T.ok
  coords := T.combine
  form := T.twice
  natural := T.twice_natural
  degree := T.twice_degree pos
  value := T.twice_value pos

variable [DecidableEq F] [CharP F 2] {c : F}
def tower (h : Good c) : (j : ℕ) → Chart F (2^j)
  | 0 => start h
  | j+1 => (show 2^j+2^j = 2^(j+1) by rw [pow_succ,mul_two]) ▸
      (tower h j).double (Nat.pow_pos (by decide))

end Chart

end CubicHP.Tower
