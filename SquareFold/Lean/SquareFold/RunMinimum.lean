module

public import SquareFold.MarkedRun

/-! The exact minimum of the insertion sum for two given populations
and independent run caps. The two caps need not be ordered. -/
@[expose] public section
namespace SquareFold.Large

theorem packed_row {ys : List ℕ} {M r : ℕ} (x n : ℕ)
    (cap : ∀ y ∈ ys, y ≤ M) (total : n*M+r ≤ ys.sum) :
    n*min x M + min x r ≤ rowMins x ys := by
  induction n generalizing ys with
  | zero =>
    simp only [Nat.zero_mul,zero_add] at total ⊢
    exact (min_le_min le_rfl total).trans (row_min x ys)
  | succ n ih =>
    rw [Nat.succ_mul] at total ⊢
    by_cases big : ∃ y ∈ ys, x ≤ y
    · obtain ⟨y,h,l⟩ := big
      have e := cap y h
      obtain ⟨a,b,rfl⟩ := List.append_of_mem h
      simp only [List.sum_append,List.sum_cons] at total
      have t := ih (ys := a++b) (fun z i => cap z (by simp at i ⊢; tauto))
        (by rw [List.sum_append]; omega)
      simp only [rowMins,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
        min_eq_left l] at t ⊢
      omega
    have eq : ys.map (min x) = ys := by
      apply List.map_congr_left (f := min x) (g := id) (l := ys) _ |>.trans (List.map_id _)
      intro y h
      exact min_eq_right (lt_of_not_ge (fun l => big ⟨y,h,l⟩)).le
    rw [rowMins,eq]
    have := Nat.mul_le_mul_left n (min_le_right x M)
    omega

def packed (E H : ℕ) : List ℕ :=
  E%H :: List.replicate (E/H) H

theorem packed_sum (E H : ℕ) : (packed E H).sum = E := by
  simp only [packed,List.sum_cons,List.sum_replicate,Nat.nsmul_eq_mul]
  rw [mul_comm,add_comm,Nat.div_add_mod]

theorem packed_min {xs ys : List ℕ} {F M : ℕ}
    (cap : ∀ y ∈ ys, y ≤ M) (total : F ≤ ys.sum) :
    runPairs xs (packed F M) ≤ runPairs xs ys := by
  have count : F/M*M+F%M ≤ ys.sum := by rw [mul_comm,Nat.div_add_mod]; exact total
  induction xs with
  | nil => simp [runPairs]
  | cons x xs ih =>
    have a := packed_row x (F/M) cap count
    have b : rowMins x (packed F M) ≤ rowMins x ys := by
      simp only [rowMins,packed,List.map_cons,List.map_replicate,List.sum_cons,
        List.sum_replicate,Nat.nsmul_eq_mul]
      unfold rowMins at a
      omega
    exact Nat.add_le_add b ih

theorem exact_min {xs ys : List ℕ} {E F H M : ℕ}
    (cx : ∀ x ∈ xs, x ≤ H) (cy : ∀ y ∈ ys, y ≤ M)
    (e : E ≤ xs.sum) (f : F ≤ ys.sum) :
    runPairs (packed E H) (packed F M) ≤ runPairs xs ys := by
  apply le_trans _ (packed_min cy f)
  rw [run_flip,run_flip xs]
  exact packed_min cx e

def positivePack (E H : ℕ) : List ℕ :=
  if E%H = 0 then List.replicate (E/H) H else packed E H

theorem positive_sum (E H : ℕ) : (positivePack E H).sum = E := by
  have z := packed_sum E H
  unfold positivePack
  split
  · rename_i r
    simpa only [packed,List.sum_cons,r,zero_add] using z
  exact z

theorem positive_parts {E H : ℕ} (h : 0 < H) : Parts (positivePack E H) H := by
  have p : ∀ i ∈ positivePack E H, 0 < i ∧ (i:ℤ) ≤ H := by
    intro i t
    have := Nat.mod_lt E h
    unfold positivePack packed at t
    split at t <;> simp only [List.mem_cons,List.mem_replicate] at t <;> omega
  exact ⟨fun i m => (p i m).1, fun i m => (p i m).2⟩

theorem positive_left (E H : ℕ) (ys : List ℕ) :
    runPairs (positivePack E H) ys = runPairs (packed E H) ys := by
  unfold positivePack
  split
  · rename_i r
    have eq : rowMins 0 ys = 0 := by
      induction ys with
      | nil => rfl
      | cons a l ih => simp only [rowMins,List.map_cons,List.sum_cons,Nat.zero_min,zero_add] at ih ⊢; exact ih
    simp only [packed,r,runPairs,List.map_cons,List.sum_cons,eq,zero_add]
  rfl

def minimumPairs (E F H M : ℤ) : ℤ :=
  runPairs (packed E.toNat H.toNat) (packed F.toNat M.toNat)

theorem minimum_lower {xs ys : List ℕ} {E F H M : ℤ}
    (l : Parts xs H) (t : Parts ys M)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ)) :
    minimumPairs E F H M ≤ (runPairs xs ys:ℤ) := by
  apply Int.ofNat_le.mpr
  exact exact_min (fun x m => by have := l.cap x m; omega)
    (fun y m => by have := t.cap y m; omega) (by omega) (by omega)

theorem minimum_attained {E F H M : ℤ} (e : 0 ≤ E) (f : 0 ≤ F) (a : 0 < H) (b : 0 < M) :
    ∃ xs ys, Parts xs H ∧ Parts ys M ∧ (xs.sum:ℤ) = E ∧ (ys.sum:ℤ) = F ∧
      (runPairs xs ys:ℤ) = minimumPairs E F H M := by
  refine ⟨positivePack E.toNat H.toNat,positivePack F.toNat M.toNat,?_,?_,?_,?_,?_⟩
  · simpa only [Int.toNat_of_nonneg a.le] using
      (positive_parts (E := E.toNat) (H := H.toNat) (by omega))
  · simpa only [Int.toNat_of_nonneg b.le] using
      (positive_parts (E := F.toNat) (H := M.toNat) (by omega))
  · rw [positive_sum,Int.toNat_of_nonneg e]
  · rw [positive_sum,Int.toNat_of_nonneg f]
  rw [positive_left,run_flip,positive_left,run_flip]
  rfl

end SquareFold.Large
