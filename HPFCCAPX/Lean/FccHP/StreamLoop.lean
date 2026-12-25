module

public import FccHP.StreamSegment

/-! Bounded iteration with a fixed start address in cell zero and the output length in cell six. -/
@[expose] public section
namespace FccHP.Stream
open Scan Format Machine NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i j n : ℕ} {σ τ υ : Store} {f : ℕ → ℕ} {p : Program}

def save := Program.seq (.assignInd (.add (.reg 0) (.reg 8)) (.reg 9))
  (.assign 8 (.add (.reg 8) (.const 1)))

def fill (p : Program) := Program.seq (.assign 8 (.const 0)) (.forN (.reg 6) (p.seq save))

theorem save_step (h : Segment r σ f i τ) (lo : 100 ≤ r) (hi : r+i+1 ≤ B)
    (base : σ 0 = r) (v : τ 9 = f i) :
    ProgramBoundedIn B τ save ∧ Segment r σ f (i+1) (save.eval τ) := by
  have b := (h.reg 0 (by decide)).trans base
  have eq : writeReg τ (r+i) (f i) 8 = i :=
    (writeReg_diff _ _ _ _ (by omega)).trans h.index
  simp only [save,ProgramBoundedIn,ExprBoundedIn,eval_seq,eval_assignInd,eval_assign,
    Expr.eval,b,h.index,v,eq]
  exact ⟨by omega,h.next lo⟩

theorem filled (lo : 100 ≤ r) (hi : r+n ≤ B) (base : σ 0 = r) (len : σ 6 = n)
    (body : ∀ i < n, ∀ τ, Segment r σ f i τ → Machine.Run B 9 τ p (f i)) :
    ProgramBoundedIn B σ (fill p) ∧ Segment r σ f n ((fill p).eval σ) := by
  let z := p.seq save
  let t := writeReg σ 8 0
  have l : t 6 = n := by simp [t,writeReg,len]
  have step (i : ℕ) (h : i < n) (τ : Store) (e : Segment r σ f i τ) :
      ProgramBoundedIn B τ z ∧ Segment r σ f (i+1) (z.eval τ) := by
    have g := body _ h τ e
    have a := save_step (e.keep g.frame lo) lo (show r+i+1 ≤ B by omega) base g.value
    exact ⟨⟨g.bounded,a.1⟩,by rw [show z = p.seq save from rfl,eval_seq]; exact a.2⟩
  have inv (i : ℕ) (h : i ≤ n) : Segment r σ f i (loopEval z i t) := by
    induction i with
    | zero => rw [loopEval_zero]; exact begin_seg _ _ _
    | succ i ih =>
      rw [loopEval_succ_snoc]
      exact (step i h _ (ih (by omega))).2
  constructor
  · refine ⟨⟨by omega,show 0 ≤ B from Nat.zero_le _⟩,show 6 ≤ B by omega,?_⟩
    rw [eval_assign,Expr.eval_const,Expr.eval_reg]
    change ∀ i < t 6, ProgramBoundedIn B (loopEval z i t) z
    rw [l]
    exact fun i h => (step i h _ (inv i h.le)).1
  rw [fill,eval_seq,eval_forN,Expr.eval_reg,eval_assign,Expr.eval_const]
  change Segment r σ f n (loopEval z (t 6) t)
  rw [l]
  exact inv n le_rfl

end FccHP.Stream
