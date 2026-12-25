module

public import FccHP.TowerSeed

/-! Adjoin a root of X² + cX + 1. The reciprocal root differs only in its constant coordinate. -/
@[expose] public section
namespace FccHP.Tower
open QuadraticAlgebra
variable {K : Type} [Field K] {c : K}

variable [Fact (∀ r, r^2 ≠ 1+c*r)]

theorem reciprocal (p : Seed c) : (generator c)⁻¹ = (⟨c,1⟩ : Next c) := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp [generator,twice p.two]

theorem Seed.step (p : Seed c) : Seed (generator c) := by
  constructor
  · ext <;> simp [p.two]
  · exact p.avoid_im _ rfl
  rw [reciprocal p]
  exact p.avoid_im _ rfl

theorem root (p : Seed c) :
    generator c + (generator c)⁻¹ = algebraMap K (Next c) c := by
  rw [reciprocal p]
  ext <;> simp [generator,p.two]
end FccHP.Tower
