module

public import FccHP.PrefixWord

/-! No scale hypotheses in this theorem. It constructs the
repeated graph explicitly, then applies the deterministic code. -/
@[expose] public section
namespace FccHP.Tripartite
open Coding Graded Seven
variable {r J C D : ℕ} {size nv : Fin J → ℕ}
  {G : ∀ i : Fin J, Tripartite (Fin (nv i)) (size i)}

theorem population_poly (big : Large r) (size nv : Fin J → ℕ) :
    population r size nv ≤ (2^(2*r) + weightDen r J * ∑ i, size i + 1) * ∑ i, nv i := by
  rw [population,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_right _ ((copy_count r size i).2.trans
    (Nat.add_le_add_right (budget_linear big size) 1))

def PrefixGuarantee (G : ∀ i : Fin J, Tripartite (Fin (nv i)) (size i))
    (C r : ℕ) (big : Large r) : Prop :=
  let code := Tape.encode big (population r size nv)
  let w := ((repeated r G).family code).word big.bits_pos
  w.length ≤ wordCoeff r * (population r size nv + total r size+1)^2 ∧
  ∀ f : Fold w,
    let result := (repeated r G).decode code big.bits_pos f.coord
    (∀ i j, (G i).Packing (localPack r size result i j)) ∧
    ∀ (a b : ℕ), Approx f a b → 2^r*a ≤ 2*b →
      ∀ i, (∀ k ≤ i, (G k).Perfect) →
        ∃ j, C*(size i-(localPack r size result i j).size) < size i

theorem graph_family (G : ∀ i : Fin J, Tripartite (Fin (nv i)) (size i))
    (hJ : 0 < J) (pos : ∀ i, 0 < size i)
    (degree : ∀ i, Copies Finset.univ (G i).vertex 36) (C l : ℕ) :
    PrefixGuarantee G C (parameter J C l) (parameter_ok J C l).1 :=
  prefix_word G hJ pos degree le_rfl (parameter_ok J C l).1
    (parameter_ok J C l).2.1 (parameter_ok J C l).2.2

end FccHP.Tripartite
