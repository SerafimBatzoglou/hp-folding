module

public import CubicHP.ExpanderReduction
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.FieldSimp

/-! A deterministic quadratic step over any suitable binary field.
    The new generator is suitable again. -/
@[expose] public section
namespace CubicHP.Tower

variable {F : Type} [Field F]

structure Good (c : F) : Prop where
  nz : c ≠ 0
  first : ∀ z, z^2 + z ≠ c
  second : ∀ z, z^2 + z ≠ c⁻¹

theorem base : Good (1 : ZMod 2) :=
  ⟨one_ne_zero, by decide +kernel, by decide +kernel⟩

variable [CharP F 2] {c : F}

theorem no_root (h : Good c) : ∀ r, r^2 ≠ 1 + c*r := by
  intro r eq
  apply h.second ((r+1)/c)
  have nz := h.nz
  field_simp
  rw [mul_add,← pow_two,CharTwo.add_sq,eq,one_pow,mul_comm (r+1)]
  rw [add_right_comm 1 (c*r) 1,CharTwo.add_self_eq_zero,zero_add,mul_add,mul_one]
  rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]

abbrev Next (c : F) := QuadraticAlgebra F 1 c

open QuadraticAlgebra

def root (c : F) : Next c := omega

omit [CharP F 2] in
theorem square (c : F) : root c ^ 2 = 1 + algebraMap F (Next c) c * root c := by
  rw [root,pow_two,omega_mul_omega_eq_algebraMap,map_one]

theorem char_next (c : F) : CharP (Next c) 2 := by
  constructor
  intro n
  change (n : QuadraticAlgebra F 1 c) = 0 ↔ _
  rw [← map_natCast (algebraMap F (Next c)),map_eq_zero_iff _ (algebraMap F (Next c)).injective]
  exact CharP.cast_eq_zero_iff F 2 n

omit [CharP F 2] in
theorem root_ne (c : F) : root c ≠ 0 := by
  intro e
  have eq := congrArg QuadraticAlgebra.im e
  exact (one_ne_zero : (1:F) ≠ 0) eq

theorem reciprocal (c : F) [Fact (∀ r, r^2 ≠ 1 + c*r)] :
    (root c)⁻¹ = root c + algebraMap F (Next c) c := by
  have := char_next c
  apply inv_eq_of_mul_eq_one_right
  rw [mul_add,← pow_two,square,mul_comm (root c),add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem good_next (h : Good c) [Fact (∀ r, r^2 ≠ 1 + c*r)] : Good (root c) := by
  have bad (z : Next c) : (z^2 + z).im ≠ 1 := by
    intro e
    rw [pow_two,im_add,im_mul,mul_comm z.im z.re,CharTwo.add_self_eq_zero,zero_add] at e
    apply h.first (c*z.im)
    calc
      _ = c * (c*z.im*z.im + z.im) := by ring
      _ = c := by rw [e,mul_one]
  exact ⟨root_ne _,fun z e => bad z (by rw [e]; rfl),fun z e => bad z (by
    rw [e,reciprocal,root,im_add,im_omega,← C_eq_algebraMap,im_C,add_zero])⟩

end CubicHP.Tower
