module

public import CubicHP.Weights
import Mathlib.Tactic.Ring.Basic

/-! The weights, rounded in integers before any packing is known,
    work simultaneously for every possible last feasible index. -/
@[expose] public section
namespace CubicHP.Threshold

variable {r J q Δ : ℕ}
def base (r : ℕ) (s : Fin J → ℕ) := 2^(2*r) + ∑ i, s i
def count (r : ℕ) (s : Fin J → ℕ) := copies (r^100) (base r s) s
def weight (r : ℕ) (s : Fin J → ℕ) (i : Fin J) := count r s i * s i
def total (r : ℕ) (s : Fin J → ℕ) := ∑ i, weight r s i
def later (r : ℕ) (s : Fin J → ℕ) (k : Fin J) :=
  ∑ i ∈ Finset.univ.filter (fun i => k < i), weight r s i

theorem valid {s : Fin J → ℕ} (r : ℕ) (pos : ∀ i, 0 < s i) (i : Fin J) :
    0 < s i ∧ s i ≤ base r s := by
  have h : s i ≤ ∑ j, s j :=
    Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  exact ⟨pos i,h.trans (Nat.le_add_left _ _)⟩

theorem factor (b : 4096 ≤ r) : 2 ≤ r^100 :=
  le_trans (by omega : 2 ≤ r) (Nat.le_pow (by decide))

theorem weights {s : Fin J → ℕ} (b : 4096 ≤ r) (pos : ∀ i, 0 < s i) (k : Fin J) :
    2^(2*r) ≤ total r s ∧ 0 < weight r s k ∧
    total r s ≤ 4*(r^100)^J * weight r s k ∧ r^100 * later r s k ≤ 4*weight r s k := by
  have f := factor b
  have h : target (r^100) (base r s) k ≤ weight r s k :=
    (round f k (pos k) (valid r pos k).2).1
  have e : base r s ≤ weight r s k :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < r^100))).trans h
  have a : 2^(2*r) ≤ base r s := Nat.le_add_right _ _
  have t : weight r s k ≤ total r s :=
    Finset.single_le_sum (f := weight r s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  refine ⟨(a.trans e).trans t,lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) (a.trans e),?_,?_⟩
  · have all : r^100 * total r s ≤ 4*base r s*(r^100)^J :=
      part_bound f (valid r pos) Finset.univ J (by intro i _; unfold power; omega)
    refine ((Nat.le_mul_of_pos_left _ (by omega : 0 < r^100)).trans all).trans ?_
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_left _ e
  · have part : r^100 * later r s k ≤ 4*base r s*(r^100)^power k := by
      refine part_bound f (valid r pos) (Finset.univ.filter (fun i => k < i)) _ ?_
      intro i hi
      have lt := (Finset.mem_filter.mp hi).2
      unfold power
      omega
    rw [Nat.mul_assoc] at part
    exact part.trans (Nat.mul_le_mul_left 4 h)

theorem total_upper {s : Fin J → ℕ} (b : 4096 ≤ r) (pos : ∀ i, 0 < s i) :
    total r s ≤ 4*base r s*(r^100)^J :=
  (Nat.le_mul_of_pos_left _ (by have := factor b; omega : 0 < r^100)).trans
    (part_bound (factor b) (valid r pos) Finset.univ J (by intro i _; unfold power; omega))

end CubicHP.Threshold
