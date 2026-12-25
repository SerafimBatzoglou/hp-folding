module

public import SquareFold.RunComparison

/-! A cap of M and a total of M+t force the sum of pairwise
minima to be at least M+3t when 0 ≤ t ≤ M. Two rows of the
concentrated partition suffice for this inequality. -/
@[expose] public section
namespace SquareFold.Large

/-- Truncate at x. If one entry reaches x, remove it and apply
the elementary minimum bound to the remainder. -/
theorem double_row {ys : List ℕ} {M t x : ℕ}
    (cap : ∀ y ∈ ys, y ≤ M) (total : M+t ≤ ys.sum) (bound : x ≤ M) :
    x + min x t ≤ rowMins x ys := by
  by_cases big : ∃ y ∈ ys, x ≤ y
  · obtain ⟨y,h,l⟩ := big
    have e := cap y h
    obtain ⟨a,b,rfl⟩ := List.append_of_mem h
    have := row_min x (a++b)
    simp only [List.sum_append,List.sum_cons] at total
    simp only [rowMins,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
      min_eq_left l] at this ⊢
    omega
  have eq : ys.map (min x) = ys := by
    apply List.map_congr_left (f := min x) (g := id) (l := ys) _ |>.trans (List.map_id _)
    intro y h
    have lt : y < x := lt_of_not_ge (fun l => big ⟨y,h,l⟩)
    exact min_eq_right lt.le
  rw [rowMins,eq]
  omega

theorem two_parts {xs ys : List ℕ} {M t : ℕ}
    (a : ∀ x ∈ xs, x ≤ M) (b : ∀ y ∈ ys, y ≤ M)
    (l : M+t ≤ xs.sum) (r : M+t ≤ ys.sum) (hi : t ≤ M) :
    M + 3*t ≤ runPairs xs ys := by
  have z : xs.sum + rowMins t xs ≤ runPairs xs ys := by
    clear l hi
    induction xs with
    | nil => simp [rowMins,runPairs]
    | cons x xs ih =>
      have e := ih (fun u h => a u (List.mem_cons_of_mem _ h))
      have v := double_row b r (a x (by simp))
      simp only [rowMins,runPairs,List.map_cons,List.sum_cons] at *
      omega
  have := double_row a l hi
  omega

theorem Parts.concentrated {xs ys : List ℕ} {v W r : ℤ}
    (a : Parts xs v) (b : Parts ys v) (low : v < W)
    (l : r ≤ (xs.sum:ℤ)) (h : r ≤ (ys.sum:ℤ)) (hi : r ≤ 2*W-2) :
    3*r-2*(W-1) ≤ (runPairs xs ys:ℤ) := by
  by_cases small : r ≤ W-1
  · have := runs_min xs ys
    omega
  have z : 0 ≤ W-1 := by omega
  have k := two_parts (xs := xs) (ys := ys) (M := (W-1).toNat) (t := (r-W+1).toNat)
    (fun x m => by have := a.cap x m; omega)
    (fun x m => by have := b.cap x m; omega) (by omega) (by omega) (by omega)
  omega

end SquareFold.Large
