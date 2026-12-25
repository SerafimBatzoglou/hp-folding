module

public import SquareFold.RunMinimum

/-! A separate budget for sites above the usual cap, shared across
all parts. Compare rows below and above that cap separately. -/
@[expose] public section
namespace SquareFold.Large

def excess (H : ℕ) (xs : List ℕ) := xs.map (fun x => x-H)

def shared (E H C u : ℕ) : List ℕ :=
  let v := u / (C-H)
  let z := u % (C-H)
  let B := (v+1)*H+u
  if 0 < H ∧ H < C ∧ B ≤ E then
    (H+z) :: (List.replicate v C ++ packed (E-B) H)
  else packed E C

variable {xs : List ℕ} {C H E u : ℕ}

theorem split_mins (xs : List ℕ) (H t : ℕ) (le : H ≤ t) :
    rowMins t xs = rowMins H xs + rowMins (t-H) (excess H xs) := by
  induction xs with
  | nil => simp [rowMins,excess]
  | cons a xs ih =>
    simp only [rowMins,excess,List.map_cons,List.sum_cons] at *
    omega

theorem split_sum (xs : List ℕ) (H : ℕ) :
    rowMins H xs + (excess H xs).sum = xs.sum := by
  induction xs with
  | nil => simp [rowMins,excess]
  | cons a xs ih =>
    simp only [rowMins,excess,List.map_cons,List.sum_cons] at *
    omega

theorem packed_le (t : ℕ) (cap : ∀ x ∈ xs, x ≤ C) (e : E ≤ xs.sum) :
    rowMins t (packed E C) ≤ rowMins t xs := by
  simpa [runPairs] using (packed_min (xs := [t]) cap e)

theorem high_shared (t : ℕ) (ht : H ≤ t) (hc : H < C)
    (cap : ∀ x ∈ xs, x ≤ C) (e : E ≤ xs.sum) (s : (excess H xs).sum ≤ u) (b : u ≤ E) :
    E-u + rowMins (t-H) (packed u (C-H)) ≤ rowMins t xs := by
  let L := excess H xs
  let d := u - L.sum
  let Y := L ++ List.replicate d 1
  have total : u ≤ Y.sum := by
    simp only [Y,d,List.sum_append,List.sum_replicate,Nat.nsmul_eq_mul,mul_one]
    omega
  have small (y : ℕ) (hy : y ∈ Y) : y ≤ C-H := by
    rcases List.mem_append.mp hy with m|m
    · obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
      exact Nat.sub_le_sub_right (cap x h) _
    have := List.mem_replicate.mp m
    omega
  have g := packed_le (t-H) small total
  have split := split_sum xs H
  rw [split_mins xs H t ht]
  have h : d * min (t-H) 1 ≤ d := by
    simpa using Nat.mul_le_mul_left d (min_le_right (t-H) 1)
  simp only [Y,rowMins,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
    Nat.nsmul_eq_mul,d,L] at *
  omega

theorem low_shared (t r v : ℕ) (ht : t ≤ H)
    (e : v*H+r+u ≤ xs.sum) (s : (excess H xs).sum ≤ u) :
    v*t + rowMins t (packed r H) ≤ rowMins t xs := by
  let Y := xs.map (min H)
  have sm (x : ℕ) (m : x ∈ Y) : x ≤ H := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    exact min_le_left _ _
  have eq : rowMins t Y = rowMins t xs := by
    simp only [rowMins,Y,List.map_map]
    congr 2
    funext i
    simp [Function.comp,← min_assoc,min_eq_left ht]
  have sum : (v+r/H)*H+r%H ≤ Y.sum := by
    have := split_sum xs H
    have q : r/H*H+r%H = r := by rw [Nat.mul_comm,Nat.div_add_mod]
    change _ ≤ rowMins H xs
    rw [Nat.add_mul]
    omega
  have lower := packed_row t _ sm sum
  rw [eq,min_eq_left ht,Nat.add_mul] at lower
  simpa only [rowMins,packed,List.map_cons,List.map_replicate,List.sum_cons,List.sum_replicate,
    Nat.nsmul_eq_mul,min_eq_left ht,add_comm,add_left_comm,add_assoc] using lower

theorem shared_row (t : ℕ) (cap : ∀ x ∈ xs, x ≤ C)
    (e : E ≤ xs.sum) (s : (excess H xs).sum ≤ u) :
    rowMins t (shared E H C u) ≤ rowMins t xs := by
  let v := u / (C-H)
  let z := u % (C-H)
  let B := (v+1)*H+u
  change rowMins t (if 0 < H ∧ H < C ∧ B ≤ E then
    (H+z) :: (List.replicate v C ++ packed (E-B) H) else packed E C) ≤ _
  split
  case isFalse => exact packed_le t cap e
  rename_i ok
  obtain ⟨pos,hc,fit⟩ := ok
  have eq : B = (v+1)*H+u := rfl
  have row : rowMins t ((H+z)::(List.replicate v C ++ packed (E-B) H)) =
      min t (H+z) + (v * min t C + rowMins t (packed (E-B) H)) := by
    simp [rowMins]
  rw [row]
  rcases le_total t H with ht|ht
  · have p := low_shared (H := H) (u := u) t (E-B) (v+1) ht (by omega) s
    rw [Nat.succ_mul] at p
    rw [min_eq_left (by omega : t ≤ H+z),min_eq_left (by omega : t ≤ C)]
    omega
  have tail : rowMins t (packed (E-B) H) = E-B := by
    have q := packed_sum (E-B) H
    have le := (Nat.mod_lt (E-B) pos).le.trans ht
    simpa only [rowMins,packed,List.map_cons,List.map_replicate,min_eq_right ht,
      min_eq_right le] using q
  rw [tail,show min t (H+z) = H + min (t-H) z by omega,
    show min t C = H + min (t-H) (C-H) by omega,Nat.mul_add]
  have r := high_shared t ht hc cap e s (by omega)
  have p : rowMins (t-H) (packed u (C-H)) =
      min (t-H) z + v * min (t-H) (C-H) := by
    simp [rowMins,packed,z,v]
  rw [p] at r
  rw [Nat.succ_mul] at eq
  omega

theorem shared_min (ys : List ℕ) (cap : ∀ x ∈ xs, x ≤ C)
    (e : E ≤ xs.sum) (s : (excess H xs).sum ≤ u) :
    runPairs ys (shared E H C u) ≤ runPairs ys xs := by
  induction ys with
  | nil => exact le_rfl
  | cons y ys ih => exact Nat.add_le_add (shared_row y cap e s) ih

theorem shared_both {ys : List ℕ} {K D F v : ℕ} (cap : ∀ x ∈ xs, x ≤ C)
    (e : E ≤ xs.sum) (s : (excess H xs).sum ≤ u) (other : ∀ y ∈ ys, y ≤ D)
    (f : F ≤ ys.sum) (r : (excess K ys).sum ≤ v) :
    runPairs (shared E H C u) (shared F K D v) ≤ runPairs xs ys := by
  apply le_trans _ (shared_min xs other f r)
  rw [run_flip,run_flip xs]
  exact shared_min _ cap e s

end SquareFold.Large
