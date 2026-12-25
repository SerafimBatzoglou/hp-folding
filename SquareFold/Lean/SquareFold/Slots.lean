module

public import SquareFold.Heads
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Delete empty lists only after counting the contributions of the
entire product of representatives. Equal positive lengths at different
representatives occur with their full multiplicities. -/
@[expose] public section
namespace SquareFold.Units
open Large

def bins (A : Finset ℤ) (p : ℤ → ℕ) :=
  ((A.filter fun x => 0 < p x).sort (· ≤ ·)).map p

def live (n : ℕ) : ℕ := if 0 < n then 1 else 0

variable (A B : Finset ℤ) (p q : ℤ → ℕ)

theorem bins_map (f : ℕ → ℕ) (zero : f 0 = 0) :
    ((bins A p).map f).sum = ∑ x ∈ A, f (p x) := by
  rw [bins,List.map_map,← Multiset.sum_coe,← Multiset.map_coe,Finset.sort_eq,
    Finset.sum_map_val,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Function.comp_apply]
  split
  · rfl
  rename_i e
  rw [show p x = 0 by omega, zero]

theorem bins_sum : (bins A p).sum = ∑ x ∈ A, p x := by
  simpa using bins_map A p id rfl

theorem bins_length : (bins A p).length = ∑ x ∈ A, live (p x) := by
  unfold bins live
  rw [List.length_map,Finset.length_sort,← Finset.sum_filter,Finset.sum_const]
  simp

theorem rows (x : ℕ) : rowMins x (bins A p) = ∑ z ∈ A, min x (p z) :=
  bins_map A p (min x) (by simp)

theorem block_sum : runPairs (bins B q) (bins A p) =
    ∑ z ∈ A ×ˢ B, min (p z.1) (q z.2) := by
  have h : rowMins 0 (bins A p) = 0 := by simp [rows]
  rw [runPairs,bins_map B q _ h,Finset.sum_product,Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by simp only [rows,min_comm (q y)]

theorem block_count : (bins B q).length * (bins A p).length =
    ∑ z ∈ A ×ˢ B, live (p z.1) * live (q z.2) := by
  rw [bins_length,bins_length,mul_comm,Finset.sum_product,Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _

end SquareFold.Units
