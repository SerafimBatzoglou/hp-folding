module

public import FccHP.TowerFactors

/-! Explicit monic irreducible moduli of every power-of-two degree from a seed. -/
@[expose] public section
namespace FccHP.Tower
open QuadraticAlgebra
variable {K : Type} [Field K] {c : K}

open Polynomial
noncomputable section

theorem Seed.swap (p : Seed c) : Seed c⁻¹ :=
  ⟨p.two,p.inverse,by rw [inv_inv]; exact p.direct⟩

theorem irreducible (p : Seed c) (n : ℕ) : Irreducible (modulus c n) := by
  induction n generalizing K with
  | zero =>
    apply Polynomial.irreducible_of_degree_eq_one
    obtain ⟨m,d⟩ := degree_info c 0
    rw [degree_eq_natDegree m.ne_zero,d,pow_zero,Nat.cast_one]
  | succ n ih =>
    let : Fact (∀ r, r^2 ≠ 1+c*r) := p.irred
    have step := p.step
    have eq := split_eq (algebraMap K (Next c)) _ _ (root p) (mul_inv_cancel₀ step.nz) n
    obtain ⟨m,d⟩ := degree_info c (n+1)
    have h : modulus c (n+1) ≠ 1 := by
      intro e
      rw [e,natDegree_one] at d
      exact (Nat.pow_pos (by decide : 0 < 2)).ne d
    exact descend _ m h (degree_info _ _).1 (ih step) (ih step.swap) eq (outside c n)
end

end FccHP.Tower
