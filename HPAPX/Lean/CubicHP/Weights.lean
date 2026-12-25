module

public import CubicHP.Squeeze
import Mathlib.Tactic.Ring.Basic

/-! Integer weights for the J threshold components. We round up
    by adding one copy even at exact divisibility. -/
@[expose] public section
namespace CubicHP.Threshold
variable {J R : ℕ}

def power (i : Fin J) := J-1-i.val

def target (R base : ℕ) (i : Fin J) := base * R^power i
def copies (R base : ℕ) (s : Fin J → ℕ) (i : Fin J) := target R base i / s i + 1
def mass (R base : ℕ) (s : Fin J → ℕ) (i : Fin J) := copies R base s i * s i

theorem round {base : ℕ} {s : Fin J → ℕ} (b : 2 ≤ R)
    (i : Fin J) (pos : 0 < s i) (le : s i ≤ base) :
    target R base i ≤ mass R base s i ∧ mass R base s i ≤ 2*target R base i := by
  have h : base ≤ target R base i :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have := Nat.div_add_mod' (target R base i) (s i)
  have := Nat.mod_lt (target R base i) pos
  rw [mass,copies,Nat.add_mul,Nat.one_mul]
  omega

theorem geometric (b : 2 ≤ R) (t : ℕ) :
    R*(∑ e ∈ Finset.range t, R^e) ≤ 2*R^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ,Nat.mul_add,Nat.pow_succ']
    have := Nat.mul_le_mul_right (R^t) b
    omega

theorem part_bound {base : ℕ} {s : Fin J → ℕ} (b : 2 ≤ R)
    (valid : ∀ i, 0 < s i ∧ s i ≤ base) (S : Finset (Fin J))
    (t : ℕ) (inside : ∀ i ∈ S, power i < t) :
    R*(∑ i ∈ S, mass R base s i) ≤ 4*base*R^t := by
  have sub : S.image power ⊆ Finset.range t := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_range.mpr (inside i hi)
  have inj : Set.InjOn (power (J := J)) ↑S := by
    intro i _ j _ e
    unfold power at e
    exact Fin.ext (by omega)
  have bound : (∑ i ∈ S, R^power i) ≤ ∑ e ∈ Finset.range t, R^e := by
    rw [← Finset.sum_image (f := fun e => R^e) inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have small : (∑ i ∈ S, mass R base s i) ≤ 2*base * ∑ i ∈ S, R^power i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      rw [Nat.mul_assoc]
      exact (round b i (valid i).1 (valid i).2).2)
  refine (Nat.mul_le_mul_left R small).trans ?_
  rw [Nat.mul_left_comm R]
  refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left R bound).trans (geometric b t))).trans ?_
  exact le_of_eq (by ring)

end CubicHP.Threshold
