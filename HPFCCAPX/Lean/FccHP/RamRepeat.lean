module

public import FccHP.RamPrefix

/-! The loop bound is sampled once on entry, so the body may reuse its register. -/
@[expose] public section
namespace FccHP.Machine
open Scan Format NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i n : ℕ} {σ τ υ : Store} {e ρ : Env} {x y : Term}

theorem sum_run {f : ℕ → ℕ} {p : Program} (big : 100 ≤ B) (hi : r+2 < 100)
    (init : σ (r+2) = n) (b : n ≤ B) (c : total f n ≤ B)
    (body : ∀ j < n, ∀ τ, Frame r σ τ → τ (r+1) = j → Run B (r+2) τ p (f j)) :
    Run B r σ (repeatSum r p) (total f n) := by
  let z := p.seq (accumulate r)
  let t := (start r).eval σ
  have ez : t (r+2) = n := by simp [t,start,writeReg,init]
  have step (i : ℕ) (h : i < n) (τ : Store) (v : Prefix r σ f i τ) :
      ProgramBoundedIn B τ z ∧ Prefix r σ f (i+1) (z.eval τ) := by
    have g := body i h τ v.frame v.index
    have l := v.refresh g.frame
    refine ⟨⟨g.bounded,add_bound l big hi g.value h b c⟩,?_⟩
    rw [show z = p.seq (accumulate r) from rfl,eval_seq]
    exact next_state l hi g.value
  have inv (i : ℕ) (h : i ≤ n) : Prefix r σ f i (loopEval z i t) := by
    induction i with
    | zero => rw [loopEval_zero]; exact start_state _ _ hi
    | succ i ih =>
      rw [loopEval_succ_snoc]
      exact (step i h _ (ih (by omega))).2
  have v := inv n le_rfl
  change Run B r σ ((start r).seq (.forN (.reg (r+2)) z)) (total f n)
  constructor
  · refine ⟨?_,(show r+2 ≤ B by omega),?_⟩
    · simp only [start,ProgramBoundedIn,ExprBoundedIn]; omega
    change ∀ i < t (r+2), ProgramBoundedIn B (loopEval z i t) z
    rw [ez]
    exact fun i h => (step i h _ (inv i h.le)).1
  · rw [eval_seq,eval_forN,Expr.eval_reg,show (start r).eval σ (r+2) = n from ez]
    exact v.frame
  rw [eval_seq,eval_forN,Expr.eval_reg,show (start r).eval σ (r+2) = n from ez]
  exact v.sum

end FccHP.Machine
