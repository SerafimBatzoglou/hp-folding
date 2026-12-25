module

public import FccHP.SeriesAppend

/-! One shifted query per component computes any bit of a concatenation, including empty components and past-end reads. -/
@[expose] public section
namespace FccHP.Series
open Scan NPComplete.CookLevin
open Format (Data)
variable {S T : Type} {b c d k l m n : ℕ}

def join (f : Fin n → Data) := (List.ofFn f).flatten

def start (f : Fin n → Data) (i : Fin n) :=
  ∑ j : Fin i.val, (f (j.castLE i.isLt.le)).length

theorem start_zero (f : Fin (n+1) → Data) : start f 0 = 0 := by simp [start]

theorem start_succ (f : Fin (n+1) → Data) (i : Fin n) :
    start f i.succ = (f 0).length + start (fun j => f j.succ) i := by
  simp only [start,Fin.val_succ]
  rw [Fin.sum_univ_succ]
  rfl

theorem size (f : Fin n → Data) : (join f).length = ∑ i, (f i).length := by
  induction n with
  | zero => simp [join]
  | succ n ih =>
    rw [join,List.ofFn_succ,List.flatten_cons,List.length_append,Fin.sum_univ_succ]
    rw [← ih (fun i => f i.succ)]
    rfl

theorem shift (a : Data) (i j k : ℕ) :
    cell a (i-(j+k))*flag (j+k ≤ i) =
      cell a (i-j-k)*flag (k ≤ i-j)*flag (j ≤ i) := by
  rw [Nat.sub_add_eq]
  by_cases h : j ≤ i
  · simp [flag,h,show j+k ≤ i ↔ k ≤ i-j by omega]
  simp [flag,h,show ¬j+k ≤ i by omega]

theorem query (f : Fin n → Data) (p : ℕ) :
    cell (join f) p = ∑ i, cell (f i) (p-start f i)*flag (start f i ≤ p) := by
  induction n generalizing p with
  | zero => simp [join,cell]
  | succ n ih =>
    have e : join f = f 0 ++ join (fun j => f j.succ) := by
      rw [join,List.ofFn_succ,List.flatten_cons]; rfl
    rw [e,append_cell,Fin.sum_univ_succ,ih,Finset.sum_mul]
    simp only [start_zero,Nat.sub_zero,show flag (0 ≤ p) = 1 from ite_eq_left (Nat.zero_le _),mul_one]
    apply congrArg (cell (f 0) p + ·)
    apply Finset.sum_congr rfl
    intro i _
    rw [start_succ,shift]

end FccHP.Series
