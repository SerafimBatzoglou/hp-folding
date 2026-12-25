module

public import FccHP.TemplateStep

/-! Find the end of a specified number of unary fields, even when followed by an arbitrary binary suffix. -/
@[expose] public section
namespace FccHP.Access
open GraphTape Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data Field unary rows finite)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ}

def zeros (a : Data) (i : ℕ) :=
  ∑ j : Fin i, flag (cell a j.val = 0)

def boundary (a : Data) (n : ℕ) :=
  ∑ i : Fin a.length, flag (zeros a i.val < n)

theorem zeros_cons (b : Bool) (a : Data) (i : ℕ) :
    zeros (b::a) (i+1) = flag (b.toNat = 0) + zeros a i := by
  simp only [zeros,Fin.sum_univ_succ]
  rfl

theorem skipTrue (a : Data) (k : ℕ) :
    boundary (true::a) (k+1) = 1 + boundary a (k+1) := by
  unfold boundary
  rw [List.length_cons,Fin.sum_univ_succ]
  simp [zeros_cons,flag,show zeros (true::a) 0 = 0 by simp [zeros]]

theorem skipFalse (a : Data) (k : ℕ) :
    boundary (false::a) (k+1) = 1 + boundary a k := by
  unfold boundary
  rw [List.length_cons,Fin.sum_univ_succ]
  simp [zeros_cons,flag,show zeros (false::a) 0 = 0 by simp [zeros],Nat.add_comm 1]

theorem skip (a : Data) (x k : ℕ) :
    boundary (unary.write x ++ a) (k+1) = x+1+boundary a k := by
  change boundary (Format.unaries x ++ a) (k+1) = _
  induction x with
  | zero => exact skipFalse a k
  | succ x ih =>
    rw [Format.unaries,List.cons_append,skipTrue,ih]
    omega

theorem none (a : Data) : boundary a 0 = 0 := by simp [boundary,flag]

def get (a : Data) (j : ℕ) := boundary a (j+1) - boundary a j - 1

theorem first (a : Data) (x : ℕ) : get (unary.write x ++ a) 0 = x := by
  rw [get,skip,none,none]
  omega

theorem later (a : Data) (x i : ℕ) :
    get (unary.write x ++ a) (i+1) = get a i := by
  rw [get,skip,skip,get,Nat.add_sub_add_left]
end FccHP.Access
