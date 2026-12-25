module

public import CubicHP.TowerChart

/-! Substitute two homogeneous quadratic expressions and combine the two
    halves. Each step takes the degree bound n-1 to 2n-1. -/
@[expose] public section
namespace CubicHP.Tower
open Polynomial
variable {F : Type} [Field F]

namespace Chart
variable {n : ℕ} (T : Chart F n)

scoped instance canDouble : Fact (∀ r, r^2 ≠ 1 + T.x*r) := ⟨no_root T.ok⟩

def combine : Next T.x ≃ (Fin (n+n) → F) :=
  (((QuadraticAlgebra.equivProd 1 T.x).trans (Equiv.prodCongr T.coords T.coords)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) F).symm).trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _))

def adjust (z : Next T.x) := z / root T.x ^ (n-1)

def twice : Form F (Next T.x) :=
  fun φ z r s =>
    let v := T.adjust z
    let a := r^2+s^2
    let b := r*s
    s * T.form φ v.re a b + r * T.form φ v.im a b

theorem twice_natural {R S : Type} [CommRing R] [CommRing S] (φ : F →+* R) (ψ : R →+* S)
    (v : Next T.x) (r s : R) :
    ψ (T.twice φ v r s) = T.twice (ψ.comp φ) v (ψ r) (ψ s) := by
  simp only [twice,map_add,map_mul,map_pow,T.natural]

theorem twice_degree (pos : 0 < n) (v : Next T.x) (p q : F[X]) (b : ℕ)
    (a : p.natDegree ≤ b) (d : q.natDegree ≤ b) :
    (T.twice C v p q).natDegree ≤ (n+n-1)*b := by
  have hi : (p^2+q^2).natDegree ≤ 2*b := by
    refine (natDegree_add_le _ _).trans ?_
    rw [natDegree_pow,natDegree_pow]
    omega
  have lo : (p*q).natDegree ≤ 2*b := natDegree_mul_le.trans (by omega)
  have eq : (n+n-1)*b = b + (n-1)*(2*b) := by
    rw [show n+n-1 = 1+(n-1)*2 by omega,add_mul,one_mul,mul_assoc]
  rw [eq]
  unfold twice
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans (Nat.add_le_add d (T.degree _ _ _ _ hi lo))
  · exact natDegree_mul_le.trans (Nat.add_le_add a (T.degree _ _ _ _ hi lo))

end Chart

end CubicHP.Tower
