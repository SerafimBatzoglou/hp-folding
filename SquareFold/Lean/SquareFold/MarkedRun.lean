module

public import SquareFold.PriorityLimit

/-! Retain the number of nonempty bins in the marked charge. One
ordinary bill limits the number of bins that can occur on either arm. -/
@[expose] public section
namespace SquareFold.Large

theorem run_flip (xs ys : List ℕ) : runPairs xs ys = runPairs ys xs := by
  have step (x : ℕ) (l : List ℕ) :
      runPairs ys (x::l) = rowMins x ys + runPairs ys l := by
    induction ys with
    | nil => simp [rowMins,runPairs]
    | cons y ys ih =>
      simp only [runPairs,rowMins,List.map_cons,List.sum_cons,min_comm y x] at ih ⊢
      omega
  induction xs with
  | nil => simp [runPairs,rowMins]
  | cons x xs ih =>
    rw [step,← ih]
    rfl

namespace Parts
variable {xs ys : List ℕ} {M r K : ℤ}

theorem strip (l : Parts xs M) (t : Parts ys M) :
    runPairs xs ys = xs.length*ys.length + runPairs (peel xs) (peel ys) := by
  induction xs with
  | nil => simp [runPairs,peel]
  | cons x xs ih =>
    have e := ih ⟨fun _ h => l.pos _ (List.mem_cons_of_mem _ h),
      fun _ h => l.cap _ (List.mem_cons_of_mem _ h)⟩
    have := row x (l.pos x (by simp)) t
    simp only [peel,runPairs,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,
      one_mul] at *
    omega

theorem peeled_cap (l : Parts xs M) (x : ℕ) (i : x ∈ peel xs) : x ≤ (M-1).toNat := by
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp i
  have := l.cap _ j
  omega

theorem marked_order (l : Parts xs M) (t : Parts ys M) (pos : 0 ≤ M)
    (lt : M < r) (a : r ≤ (xs.sum:ℤ)) (b : r ≤ (ys.sum:ℤ))
    (ord : ys.length ≤ xs.length)
    (cost : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ K)
    (k : K ≤ 2*r+6*M+6) :
    4*r-2*M-2 + xs.length*(ys.length:ℤ) ≤ 2*(runPairs xs ys:ℤ) := by
  have p := t.many (lt.trans_le b) pos
  have M1 : 1 ≤ M := by
    obtain ⟨y,i⟩ := List.exists_mem_of_ne_nil ys (show ys ≠ [] by intro e; simp [e] at p)
    have := t.pos y i
    have := t.cap y i
    omega
  have base : (xs.length:ℤ)*ys.length + r-xs.length ≤ (runPairs xs ys:ℤ) := by
    have := l.lower t
    have := l.rest
    have := t.rest
    rw [← Nat.cast_mul]
    omega
  have mult := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ ys.length by omega)
    (show 0 ≤ (xs.length:ℤ) by omega)
  have size : (xs.length:ℤ) ≤ M+1 := by linarith only [base,cost,k,mult]
  have prod := mul_nonneg (show 0 ≤ (xs.length:ℤ)-2 by omega)
    (show 0 ≤ (ys.length:ℤ)-2 by omega)
  by_cases small : r-M+1 ≤ (ys.length:ℤ)
  · linarith only [base,small,prod]
  let h := (r-M+1-ys.length).toNat
  have u := l.rest
  have v := t.rest
  have below : (M-1).toNat + h ≤ (peel ys).sum := by unfold h; omega
  have sum : (peel xs).sum + rowMins h (peel xs) ≤ runPairs (peel xs) (peel ys) := by
    have aux (zs : List ℕ) (sub : ∀ x ∈ zs, x ≤ (M-1).toNat) :
        zs.sum + rowMins h zs ≤ runPairs zs (peel ys) := by
      induction zs with
      | nil => simp [runPairs,rowMins]
      | cons z zs ih =>
        have := ih (fun _ m => sub _ (List.mem_cons_of_mem _ m))
        have := double_row t.peeled_cap below (sub z (by simp))
        simp only [runPairs,rowMins,List.map_cons,List.sum_cons] at *
        omega
    exact aux _ l.peeled_cap
  have row := row_min h (peel xs)
  have gain : (xs.length:ℤ)*ys.length + r-xs.length + (r-M+1-ys.length) ≤
      (runPairs xs ys:ℤ) := by
    have := l.strip t
    rw [← Nat.cast_mul]
    unfold h at *
    omega
  linarith only [gain,prod]

theorem marked (l : Parts xs M) (t : Parts ys M) (pos : 0 ≤ M)
    (lt : M < r) (a : r ≤ (xs.sum:ℤ)) (b : r ≤ (ys.sum:ℤ))
    (cost : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ K)
    (k : K ≤ 2*r+6*M+6) :
    4*r-2*M-2 + xs.length*(ys.length:ℤ) ≤ 2*(runPairs xs ys:ℤ) := by
  rcases le_total ys.length xs.length with h|h
  · exact l.marked_order t pos lt a b h cost k
  rw [run_flip, mul_comm (xs.length:ℤ)]
  apply t.marked_order l pos lt b a h _ k
  rw [run_flip]
  linarith only [cost]

end Parts
end SquareFold.Large
