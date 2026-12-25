module

public import SquareFold.SparseScan

/-! Bound the sum of minima by the product of the peeled totals.
The common cap after peeling is max(h,c)-1. -/
@[expose] public section
namespace SquareFold.Large

theorem area_row {xs : List ℕ} {d y : ℕ} (h : ∀ x ∈ xs, x ≤ d) (c : y ≤ d) :
    xs.sum*y ≤ d*rowMins y xs := by
  induction xs with
  | nil => simp [rowMins]
  | cons x l ih =>
    have k : x*y ≤ d*min y x := by
      rcases le_total y x with a|a
      · rw [min_eq_left a]
        exact Nat.mul_le_mul_right _ (h x (by simp))
      rw [min_eq_right a,mul_comm x]
      exact Nat.mul_le_mul_right _ c
    have i := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    simp only [rowMins,List.map_cons,List.sum_cons,add_mul,mul_add] at i ⊢
    omega

theorem area_pairs {xs ys : List ℕ} {d : ℕ} (h : ∀ x ∈ xs, x ≤ d)
    (c : ∀ y ∈ ys, y ≤ d) : xs.sum*ys.sum ≤ d*runPairs xs ys := by
  rw [run_flip]
  induction ys with
  | nil => simp
  | cons y l ih =>
    have a := area_row h (c y (by simp))
    have b := ih (fun _ m => c _ (List.mem_cons_of_mem _ m))
    simp only [runPairs,List.map_cons,List.sum_cons,mul_add] at b ⊢
    omega

namespace Parts
variable {xs ys : List ℕ} {h c d E F : ℤ}

theorem raising (x : Parts xs h) (b : h ≤ d) : Parts xs d :=
  ⟨x.pos,fun i m => (x.cap i m).trans b⟩

theorem three (x : Parts xs h) (p : 0 ≤ h) (e : 2*h < (xs.sum:ℤ)) : 3 ≤ xs.length := by
  match xs with
  | [] => simp at e; omega
  | [i] => have := x.cap i (by simp); simp at e; omega
  | [i,j] =>
    have := x.cap i (by simp)
    have := x.cap j (by simp)
    simp at e
    omega
  | _::_::_::_ => simp

theorem peeled_area (x : Parts xs h) (y : Parts ys c) (d0 : 0 ≤ d)
    (h1 : h ≤ d+1) (c1 : c ≤ d+1) :
    ((xs.sum:ℤ)-xs.length)*(ys.sum-ys.length) ≤
      d*((runPairs xs ys:ℤ)-xs.length*ys.length) := by
  have a := x.raising h1
  have b := y.raising c1
  have u := area_pairs a.peeled_cap b.peeled_cap
  have v := a.strip b
  have i : ((xs.sum:ℤ)-xs.length) = (peel xs).sum := by have := a.rest; omega
  have j : ((ys.sum:ℤ)-ys.length) = (peel ys).sum := by have := b.rest; omega
  have k : ((runPairs xs ys:ℤ)-xs.length*ys.length) = runPairs (peel xs) (peel ys) := by
    rw [← Nat.cast_mul]
    omega
  rw [i,j,k]
  rw [add_sub_cancel_right] at u
  have z := Int.ofNat_le.mpr u
  simpa only [Nat.cast_mul,Int.toNat_of_nonneg d0] using z

end Parts
end SquareFold.Large
