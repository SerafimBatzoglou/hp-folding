module

public import FccHP.ScanBits

/-! Six direction counters. All reserved codes give zero increments. -/
@[expose] public section
namespace FccHP.Scan
open Format StepCode Protect
variable {w : Word} {u a : Data} {i j k : ℕ}

def codes : Fin 6 → Fin 4 → ℕ :=
  ![![0,1,4,5],![2,3,6,7],![0,2,8,9],![1,3,10,11],![4,6,8,10],![5,7,9,11]]

def hit (d : Fin 6) (k : ℕ) : ℕ :=
  if k = codes d 0 ∨ k = codes d 1 ∨ k = codes d 2 ∨ k = codes d 3 then 1 else 0

abbrev Counts := Fin 6 → ℕ

def site (c : Counts) : Site :=
  ((c 0:ℤ) - c 1, (c 2:ℤ) - c 3, (c 4:ℤ) - c 5)

theorem hit_eq : ∀ j : Fin 16, site (fun d => hit d j.val) = step j := by decide

theorem parity : ∀ j : Fin 16, OnFCC (step j) := by decide

theorem step_or_zero : ∀ j : Fin 16, step j ∈ dirs ∨ step j = 0 := by decide

def counts (a : Data) (i k : ℕ) : Counts := fun d =>
  ∑ j ∈ Finset.range k, hit d (index a (i+j))

theorem counts_le (a : Data) (i k : ℕ) (d : Fin 6) : counts a i k d ≤ k := by
  have h (j : ℕ) (_ : j ∈ Finset.range k) : hit d (index a (i+j)) ≤ 1 := by
    unfold hit
    split <;> decide
  simpa [counts] using Finset.sum_le_sum h

theorem succ (a : Data) (i k : ℕ) :
    site (counts a i (k+1)) =
      site (counts a i k) + site (fun d => hit d (index a (i+k))) := by
  simp only [counts,site,Finset.sum_range_succ,Nat.cast_add,Prod.mk_add_mk]
  congr 1
  · abel
  congr 1 <;> abel

theorem displacement (f : Bits (size w)) (i k : ℕ) (h : i+k < w.length) :
    site (counts (List.ofFn f) i k) =
      trace (StepCode.parse w f) (i+k) - trace (StepCode.parse w f) i := by
  induction k with
  | zero => simp [counts,site]
  | succ k ih =>
    have b : i+k < w.length-1 := by omega
    rw [succ,ih (by omega),read_index f ⟨i+k,b⟩,hit_eq,← Nat.add_assoc,trace,
      dite_eq_left b]
    abel

end FccHP.Scan
