module

public import FccHP.SourceBinary

/-! Use the first output as the feasibility flag and the remaining pins as the objective bits. -/
@[expose] public section
namespace FccHP.Source
open Turing TM0 NPComplete.CookLevin
open Format (Data)
variable {u a : Data} {m n t k : ℕ} {X Y : Type}

open Verifier Protect

open Valuation

namespace Bus

variable (b : Bus t (Fin (m+1)))

def objective : Objective t b.bank.n m where
  circuit := { b.bank.circuit with out := b.pin 0 }
  bits i := b.pin i.succ

theorem state_eq (w : Bits t) : b.objective.circuit.state w = b.bank.read w := by
  have e : b.bank.circuit.correct (b.objective.circuit.state w) :=
    b.objective.circuit.state_correct w
  exact b.bank.circuit.forced _ e

theorem flag (w : Bits t) : b.objective.circuit.accept w = b.read w 0 := by
  rw [Circuit.accept,b.state_eq]
  rfl

theorem digit (w : Bits t) (i : ℕ) (h : i < m) :
    b.objective.bundle.digits w i = b.read w ⟨i+1,by omega⟩ := by
  simp only [Bundle.digits,Function.comp_apply,Objective.bundle,dite_eq_left h,b.state_eq]
  rfl

def outcome (w : Bits t) : Option ℕ :=
  if b.objective.circuit.accept w then some (b.objective.value w) else none

theorem exact_outcome (w : Bits t) (v : Option ℕ)
    (h : ∀ i, b.read w i = (write v)[i.val]?.getD false) (le : (write v).length ≤ m+1) :
    b.outcome w = v := by
  unfold outcome
  rw [b.flag,h,show (0 : Fin (m+1)).val = 0 from rfl,flag_read]
  cases v with
  | none => rfl
  | some z =>
    have g (i : ℕ) (hi : i < m) : b.objective.bundle.digits w i = Valuation.bit z i := by
      rw [digit _ _ _ hi,h]
      exact digit_read _ _
    have v := decode_low _ _ _ g
    simp only [write,List.length_cons,List.length_ofFn] at le
    rw [Nat.mod_eq_of_lt ((small z).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : bits z ≤ m)))] at v
    exact congrArg some v

end Bus

end FccHP.Source
