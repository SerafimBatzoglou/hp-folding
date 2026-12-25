module

public import FccHP.RecoverableMass

/-! Geometric domination of the total mass and every tail.
All counts are integers and no powers with negative exponents occur. -/
@[expose] public section
namespace FccHP.Graded
open Coding
variable {J r Z : ℕ} {m : Fin J → ℕ}

def weightDen (r i : ℕ) := r^exponent i
def tailMass (m : Fin J → ℕ) (i : ℕ) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin J => i ≤ j.val), m j

theorem double_den (big : Large r) (i : ℕ) : 2*weightDen r i ≤ weightDen r (i+1) := by
  have l := exponent_step i
  have t : 2 ≤ r := by have := big.lower; omega
  refine (Nat.mul_le_mul_right _ t).trans ?_
  unfold weightDen
  rw [mul_comm,← pow_succ]
  exact Nat.pow_le_pow_right (rpos big) l

theorem split_tail (m : Fin J → ℕ) (i : Fin J) :
    tailMass m i.val = m i + tailMass m (i.val+1) := by
  let A := Finset.univ.filter (fun j : Fin J => i.val+1 ≤ j.val)
  have eq : Finset.univ.filter (fun j : Fin J => i.val ≤ j.val) = insert i A := by
    ext j
    simp only [Finset.mem_insert,A,Finset.mem_filter,Finset.mem_univ,Fin.ext_iff,true_and]
    omega
  unfold tailMass
  rw [eq,Finset.sum_insert (by simp [A])]

theorem tail_bound (big : Large r)
    (lim : ∀ j, weightDen r j.val * m j ≤ 2*Z) (i : ℕ) :
    weightDen r i * tailMass m i ≤ 4*Z := by
  by_cases t : i < J
  · have h := tail_bound big lim (i+1)
    have l := (Nat.mul_le_mul_right (tailMass m (i+1)) (double_den big i)).trans h
    rw [Nat.mul_assoc] at l
    have b := lim ⟨i,t⟩
    rw [split_tail m ⟨i,t⟩,Nat.mul_add]
    dsimp at b ⊢
    omega
  have empty : Finset.univ.filter (fun j : Fin J => i ≤ j.val) = ∅ := by
    ext j
    simp
    omega
  simp [tailMass,empty]
termination_by J-i
decreasing_by omega

end FccHP.Graded
