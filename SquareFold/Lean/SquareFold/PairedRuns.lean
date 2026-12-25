module

public import SquareFold.UnequalRuns

/-! Count both isolated populations in the marked charge. -/
@[expose] public section
namespace SquareFold.Large
namespace Parts
variable {xs ys : List ℕ} {E F M K : ℤ}

theorem full_rows {H : ℤ} (l : Parts xs H) (right : H ≤ (ys.sum:ℤ)) :
    xs.sum ≤ runPairs xs ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := ih ⟨fun _ h => l.pos _ (List.mem_cons_of_mem _ h),
      fun _ h => l.cap _ (List.mem_cons_of_mem _ h)⟩
    have := row_min x ys
    have := l.cap x (by simp)
    simp only [runPairs,List.map_cons,List.sum_cons] at *
    omega

theorem strip_gain (l : Parts xs M) (t : Parts ys M) (pos : 1 ≤ M)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (big : M-1 ≤ F-ys.length) (enough : F-ys.length-(M-1) ≤ E-xs.length) :
    E-xs.length+F-ys.length-M+1 ≤ (runPairs (peel xs) (peel ys):ℤ) := by
  let h := (F-ys.length-(M-1)).toNat
  have u := l.rest
  have v := t.rest
  have below : (M-1).toNat + h ≤ (peel ys).sum := by unfold h; omega
  have aux (zs : List ℕ) (sub : ∀ x ∈ zs, x ≤ (M-1).toNat) :
      zs.sum + rowMins h zs ≤ runPairs zs (peel ys) := by
    induction zs with
    | nil => simp [runPairs,rowMins]
    | cons z zs ih =>
      have := ih (fun _ m => sub _ (List.mem_cons_of_mem _ m))
      have := double_row t.peeled_cap below (sub z (by simp))
      simp only [runPairs,rowMins,List.map_cons,List.sum_cons] at *
      omega
  have := aux _ l.peeled_cap
  have := row_min h (peel xs)
  unfold h at *
  omega

theorem count_order (l : Parts xs M) (t : Parts ys M)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (ord : ys.length ≤ xs.length) (two : 2 ≤ ys.length)
    (cost : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ K) :
    6*(xs.length:ℤ)+2*min E F ≤ K := by
  have base : (xs.length:ℤ)*ys.length + min E F-xs.length ≤ (runPairs xs ys:ℤ) := by
    have := l.lower t
    have := l.rest
    have := t.rest
    rw [← Nat.cast_mul]
    omega
  have mult := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ ys.length by omega)
    (show 0 ≤ (xs.length:ℤ) by omega)
  linarith only [base,cost,mult]

theorem paired (l : Parts xs M) (t : Parts ys M) (pos : 1 ≤ M)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ)) (big : M < min E F)
    (cost : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ K)
    (room : K+6*max E F ≤ 8*min E F+6*M+6) :
    2*E+2*F-2*M-2 + xs.length*(ys.length:ℤ) ≤ 2*(runPairs xs ys:ℤ) := by
  have p := l.many (by omega) (by omega)
  have q := t.many (by omega) (by omega)
  have size : 6*max (xs.length:ℤ) ys.length + 2*min E F ≤ K := by
    rcases le_total ys.length xs.length with h|h
    · rw [max_eq_left (by omega)]
      exact l.count_order t e f h q cost
    rw [max_eq_right (by omega),min_comm]
    apply t.count_order l f e h p
    rw [run_flip]
    linarith only [cost]
  have gain : E-xs.length+F-ys.length-M+1 ≤ (runPairs (peel xs) (peel ys):ℤ) := by
    by_cases y : M-1 ≤ F-ys.length
    · exact l.strip_gain t pos e f y (by omega)
    by_cases x : M-1 ≤ E-xs.length
    · rw [run_flip]
      have := t.strip_gain l pos f e x (by omega)
      omega
    have := runs_min (peel xs) (peel ys)
    have := l.rest
    have := t.rest
    omega
  have prod := mul_nonneg (show 0 ≤ (xs.length:ℤ)-2 by omega)
    (show 0 ≤ (ys.length:ℤ)-2 by omega)
  have eq := congrArg (fun x : ℕ => (x:ℤ)) (l.strip t)
  simp only [Nat.cast_add,Nat.cast_mul] at eq
  linarith only [gain,prod,eq]

end Parts
end SquareFold.Large
