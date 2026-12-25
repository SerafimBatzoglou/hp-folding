module

public import FccHP.AccessScan

/-! Fixed-width predicate matrices may contain zeros anywhere, so they use arithmetic offsets instead of unary delimiters. -/
@[expose] public section
namespace FccHP.Access
open GraphTape Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data Field unary rows finite)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ}

def bits (x : Fin n → Table.Bit) := (rows GraphTape.bit n).write x
def matrix (x : Fin m → Fin n → Table.Bit) := (rows (rows GraphTape.bit n) m).write x

theorem bits_len (f : Fin n → Table.Bit) : (bits f).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Iterate.flag (f 0) :: bits (fun i : Fin n => f i.succ)).length = _
    rw [List.length_cons,ih]

theorem mat_len (f : Fin m → Fin n → Table.Bit) : (matrix f).length = m*n := by
  induction m with
  | zero => simp [matrix,Format.rows,Format.empty]
  | succ m ih =>
    change (bits (f 0) ++ matrix (fun i : Fin m => f i.succ)).length = _
    rw [List.length_append,bits_len,ih,Nat.succ_mul,Nat.add_comm]

theorem bit_at (f : Fin n → Table.Bit) (a : Data) (j : Fin n) :
    cell (bits f ++ a) j.val = (Iterate.flag (f j)).toNat := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    change cell ((Iterate.flag (f 0) :: bits (fun i : Fin n => f i.succ)) ++ a) _ = _
    cases j using Fin.cases with
    | zero => rfl
    | succ i => exact ih _ i

theorem mat_at (f : Fin m → Fin n → Table.Bit) (a : Data) (i : Fin m) (j : Fin n) :
    cell (matrix f ++ a) (i.val*n+j.val) = (Iterate.flag (f i j)).toNat := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    change cell ((bits (f 0) ++ matrix (fun i : Fin m => f i.succ)) ++ a) _ = _
    rw [List.append_assoc]
    cases i using Fin.cases with
    | zero => rw [Fin.val_zero,zero_mul,zero_add,bit_at]
    | succ k =>
      rw [Fin.val_succ,Nat.succ_mul,Nat.add_comm (k.val*n),Nat.add_assoc]
      rw [Series.append_cell,bits_len]
      rw [Series.past (bits (f 0)) _ (by rw [bits_len]; omega),Nat.add_sub_cancel_left,
        show flag (n ≤ n + (k.val*n+j.val)) = 1 from ite_eq_left (by omega),mul_one,zero_add]
      exact ih _ k

theorem drop_cell (a : Data) (r j : ℕ) :
    cell a (r+j) = cell (a.drop r) j := by simp [cell,List.getElem?_drop]
end FccHP.Access
