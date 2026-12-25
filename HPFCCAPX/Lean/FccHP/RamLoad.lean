module

public import FccHP.RamLoop

/-! Install both lengths and the zero environment after the checked pair prelude. -/
@[expose] public section
namespace FccHP.Machine
open Scan Format NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i n : ℕ} {σ τ υ : Store} {e ρ : Env} {x y : Term}

open NPComplete.CookLevin

def prepare : Program :=
  .seq (.assign 2 (.const 0))
    (.assign 4 (.sub (.sub (.reg 0) (.add (.reg 3) (.reg 3))) (.const 1)))

def input (u a : Data) := pairPreludeProg.eval (bitInputStore (pairBits u a))

theorem in_spec (u a : Data) :
    PairPreludeSpec u a (bitInputStore (pairBits u a)) (input u a) :=
  (pairPreludeProg_runs u a).1

theorem prep_bound (p : PairPreludeSpec u a τ σ) (h : pairPreludeBound (pairBits u a).length ≤ B) :
    ProgramBoundedIn B σ prepare := by
  simp [prepare,ProgramBoundedIn,ExprBoundedIn,Expr.eval,writeReg,p.input_length,p.x_length,
    pairBits_length]
  rw [pairPreludeBound,pairBits_length] at h
  omega

theorem prepare_eq (p : PairPreludeSpec u a τ σ) :
    prepare.eval σ = writeReg (writeReg σ 2 0) 4 a.length := by
  simp [prepare,Expr.eval,writeReg,p.input_length,p.x_length,pairBits_length]
  rw [show 2*u.length + 1 + a.length - (u.length + u.length) - 1 = a.length by omega]

theorem cell_read (u : Data) (i : ℕ) (h : i < u.length) :
    cell u i = if u[i] then 1 else 0 := by
  simp [cell,h,Bool.toNat]

theorem ready (p : PairPreludeSpec u a τ σ) (h : pairPreludeBound (pairBits u a).length ≤ B) :
    Loaded u a B (prepare.eval σ) := by
  have big := p.bases
  have le : 100 ≤ B := le_trans (by simp [pairPreludeBound]) h
  rw [prepare_eq p]
  constructor
  · exact le
  · intro t; cases t <;> simp [lengthReg,tape,writeReg,p.x_length]
  · intro t; cases t <;> simp [base,writeReg] <;> omega
  · intro t; cases t <;> simp [base,writeReg,tape]
    · exact p.x_end_le.trans h
    exact le_trans (Nat.add_le_add_left (le_max_right _ _) _) (p.w_read_end_le.trans h)
  intro t j hj
  cases t <;> simp [tape,base,writeReg] at hj ⊢
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),p.x_bits _ hj,cell_read _ _ hj]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),
    p.w_bits _ (hj.trans_le (le_max_right _ _)),cell_read _ _ hj]
  simp [List.getD,hj]

end FccHP.Machine
