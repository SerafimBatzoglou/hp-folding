module

public import FccHP.StreamLoop

/-! Relocation in increasing order preserves the unread suffix even if the two output regions overlap. -/
@[expose] public section
namespace FccHP.Stream
open Scan Format Machine NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i j n : ℕ} {σ τ υ : Store} {f : ℕ → ℕ} {p : Program}

def get := Program.assign 9 (.regInd (.add (.reg 7) (.reg 8)))

theorem copy_step (lo : 100 ≤ r) (hi : r+n ≤ B) (src : σ 7 = r)
    (read : ∀ j < n, σ (r+j) = f j) (h : i < n) (e : Segment 100 σ f i τ) :
    Machine.Run B 9 τ get (f i) := by
  have b := (e.reg 7 (by decide)).trans src
  apply Machine.set (by omega) (by decide) _ _ _
  · simp [ExprBoundedIn,Expr.eval,b,e.index]; omega
  simp only [Expr.eval,b,e.index]
  exact (e.other _ (by omega) (Or.inr (by omega))).trans (read _ h)

def move := Program.seq (.assign 0 (.const 100)) (.seq (fill get) (.assign 1 (.reg 6)))

structure Published (n : ℕ) (f : ℕ → ℕ) (τ : Store) : Prop where
  base : τ 0 = 100
  len : τ 1 = n
  bits : ∀ j < n, τ (100+j) = f j

theorem copied (lo : 100 ≤ r) (hi : r+n ≤ B) (src : σ 7 = r) (len : σ 6 = n)
    (read : ∀ j < n, σ (r+j) = f j) :
    ProgramBoundedIn B σ move ∧ Published n f (move.eval σ) := by
  let t := writeReg σ 0 100
  have a : t 7 = r := by simp [t,writeReg,src]
  have b : t 6 = n := by simp [t,writeReg,len]
  have c : t 0 = 100 := by simp [t]
  have d : ∀ j < n, t (r+j) = f j := fun j h =>
    (writeReg_diff _ _ _ _ (by omega)).trans (read j h)
  have g := filled le_rfl (show 100+n ≤ B by omega) c b (fun _ h _ e => copy_step lo hi a d h e)
  simp only [move,eval_seq,eval_assign,Expr.eval]
  refine ⟨⟨⟨by omega,show 100 ≤ B by omega⟩,?_,⟨by omega,show 6 ≤ B by omega⟩⟩,?_⟩
  · rw [eval_assign,Expr.eval_const]; exact g.1
  refine ⟨?_,?_,?_⟩
  · rw [writeReg_diff _ _ _ _ (by decide)]
    exact (g.2.reg _ (by decide)).trans c
  · rw [writeReg_same]
    exact (g.2.reg _ (by decide)).trans b
  exact fun j h => (writeReg_diff _ _ _ _ (by omega)).trans (g.2.made j h)

end FccHP.Stream
