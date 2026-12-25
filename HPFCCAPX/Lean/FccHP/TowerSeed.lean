module

public import FccHP.PVStage
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Maintain nonexistence of Artin-Schreier solutions at both a generator and its reciprocal. -/
@[expose] public section
namespace FccHP.Tower
open QuadraticAlgebra
variable {K : Type} [Field K] {c : K}

def Avoid {F : Type} [CommRing F] (c : F) := ∀ x : F, x^2+x ≠ c

structure Seed (c : K) : Prop where
  two : (1:K)+1 = 0
  direct : Avoid c
  inverse : Avoid c⁻¹

theorem Seed.nz (p : Seed c) : c ≠ 0 := by
  intro h
  exact p.direct 0 (by simp [h])

theorem twice (h : (1:K)+1 = 0) (x : K) : x+x = 0 := by
  simpa [add_mul] using congrArg (fun a : K => a*x) h

theorem Seed.no_root (p : Seed c) (r : K) : r^2 ≠ 1+c*r := by
  intro h
  apply p.inverse ((r+1)/c)
  have nz := p.nz
  rw [inv_eq_one_div]
  field_simp
  linear_combination h + (1+r+c*r)*p.two

abbrev Next (c : K) := QuadraticAlgebra K 1 c

def generator (c : K) : Next c := ⟨0,1⟩

theorem Seed.irred (p : Seed c) : Fact (∀ r, r^2 ≠ 1+c*r) := ⟨p.no_root⟩

theorem Seed.avoid_im (p : Seed c) (y : Next c) (one : y.im = 1) : Avoid y := by
  intro z h
  have q := congrArg QuadraticAlgebra.im h
  simp only [sq,im_add,im_mul,one] at q
  rw [mul_comm z.im z.re,twice p.two,zero_add] at q
  apply p.direct (c*z.im)
  linear_combination c*q
end FccHP.Tower
