module

public import FccHP.AccessBoundary

/-! Variable-sized arrays allow a direct scan for a field and for the start of the next array. -/
@[expose] public section
namespace FccHP.Access
open GraphTape Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data Field unary rows finite)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ}

def array (f : Fin n → Fin v) := (rows (finite v) n).write f

theorem cons (f : Fin (n+1) → Fin v) :
    array f = unary.write (f 0).val ++ array (fun i : Fin n => f i.succ) := rfl

theorem pass (f : Fin n → Fin v) (a : Data) (j : ℕ) :
    boundary (array f ++ a) (n+j) = (array f).length + boundary a j := by
  induction n with
  | zero => simp [array,Format.rows,Format.empty]
  | succ n ih =>
    rw [cons,List.append_assoc,show n+1+j = n+j+1 by omega,skip,ih,
      List.length_append,Format.length_nat]
    omega

theorem endOf (f : Fin n → Fin v) (a : Data) :
    boundary (array f ++ a) n = (array f).length := by
  simpa only [Nat.add_zero,none] using pass f a 0

theorem read (f : Fin n → Fin v) (a : Data) (i : Fin n) :
    get (array f ++ a) i.val = (f i).val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [cons,List.append_assoc]
    cases i using Fin.cases with
    | zero => exact first _ _
    | succ j => rw [Fin.val_succ,later]; exact ih _ j

theorem beyond (f : Fin n → Fin v) (a : Data) (j : ℕ) :
    get (array f ++ a) (n+j) = get a j := by
  rw [get,Nat.add_assoc,pass,pass,get,Nat.add_sub_add_left]

def offset (a : Data) (r j : ℕ) := r + boundary (a.drop r) j

theorem move (a b : Data) (r : ℕ) (f : Fin n → Fin v) (h : a.drop r = array f ++ b) :
    a.drop (offset a r n) = b := by
  rw [offset,← List.drop_drop,h,endOf,List.drop_left]
end FccHP.Access
