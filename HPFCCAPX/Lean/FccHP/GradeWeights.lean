module

public import FccHP.GradeCopies

/-! A single collection of integer weights works for every possible
last satisfiable threshold. -/
@[expose] public section
namespace FccHP.Graded
open Coding
variable {J r Z : ℕ} {m size : Fin J → ℕ}

def total (r : ℕ) (size : Fin J → ℕ) := ∑ i, mass r size i

theorem total_bound (big : Large r) (pos : ∀ i, 0 < size i) (hJ : 0 < J) :
    2^(2*r) ≤ budget r size ∧ budget r size ≤ total r size ∧ total r size ≤ 4*budget r size := by
  have first := (mass_interval big pos ⟨0,hJ⟩).1
  have upper := tail_bound big (fun j => (mass_interval big pos j).2) 0
  simp [weightDen,exponent,tailMass] at first upper
  exact ⟨Nat.le_add_right _ _,first.trans (Finset.single_le_sum
    (f := mass r size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)),upper⟩

theorem weights (big : Large r) (pos : ∀ i, 0 < size i) (i : Fin J) :
    total r size ≤ 4*r^exponent i.val * mass r size i ∧
      r^exponent (i.val+1)*tailMass (mass r size) (i.val+1) ≤ 4*total r size := by
  obtain ⟨_,l,h⟩ := total_bound big pos (Nat.zero_le i.val |>.trans_lt i.isLt)
  constructor
  · rw [mul_assoc]
    exact h.trans (Nat.mul_le_mul_left _ (mass_interval big pos i).1)
  · exact (tail_bound big (fun j => (mass_interval big pos j).2) (i.val+1)).trans
      (Nat.mul_le_mul_left _ l)

theorem total_linear (big : Large r) (pos : ∀ i, 0 < size i) (hJ : 0 < J) :
    total r size ≤ 4*(2^(2*r) + weightDen r J * ∑ i, size i) :=
  (total_bound big pos hJ).2.2.trans (Nat.mul_le_mul_left _ (budget_linear big size))

end FccHP.Graded
