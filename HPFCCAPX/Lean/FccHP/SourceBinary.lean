module

public import FccHP.SourceOutput

/-! Binary values have a feasibility flag followed by little-endian digits. Blank suffix cells contribute zero. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

open Valuation

def bits (v : ℕ) := Nat.log 2 v + 1

def write : Option ℕ → Data
  | none => [false]
  | some v => true :: List.ofFn (fun i : Fin (bits v) => bit v i.val)

theorem small (v : ℕ) : v < 2^bits v := Nat.lt_pow_succ_log_self (by decide) _

theorem flag_read (v : Option ℕ) : (write v)[0]?.getD false = v.isSome := by
  cases v <;> rfl

theorem digit_read (v i : ℕ) : (write (some v))[i+1]?.getD false = bit v i := by
  simp only [write,List.getElem?_cons_succ,List.getElem?_ofFn]
  split
  · rfl
  rename_i g
  have h := (small v).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt g))
  have p := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ i))
  simp [Valuation.bit,Nat.mod_eq_of_lt p,not_le.mpr h]

theorem decode_low (f : ℕ → Bool) (v n : ℕ) (h : ∀ i < n, f i = bit v i) :
    low f n = v % 2^n := by
  induction n with
  | zero => simp [low,Nat.mod_one]
  | succ n ih => rw [low,ih (fun i l => h i (by omega)),h n n.lt_succ_self,Valuation.residue]

theorem write_inj : Function.Injective write := by
  intro x y h
  cases x <;> cases y <;> simp [write] at h
  · rfl
  rename_i u v
  have eq : write (some u) = write (some v) := by simp [write,h]
  let n := bits u + bits v
  let f := fun i => (write (some u))[i+1]?.getD false
  have val (x : ℕ) (e : write (some u) = write (some x)) (q : bits x ≤ n) :
      low f n = x := by
    rw [decode_low f x n (by intro i _; unfold f; rw [e,digit_read])]
    exact Nat.mod_eq_of_lt ((small x).trans_le (Nat.pow_le_pow_right (by decide) q))
  exact congrArg some ((val u rfl (by unfold n; omega)).symm.trans (val v eq (by unfold n; omega)))

end FccHP.Source
