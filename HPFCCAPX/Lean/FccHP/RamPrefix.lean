module

public import FccHP.RamBinary

/-! Each visited state of a sum stores the prefix total and the next index. -/
@[expose] public section
namespace FccHP.Machine
open Scan Format NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i n : ℕ} {σ τ υ : Store} {e ρ : Env} {x y : Term}

def total (f : ℕ → ℕ) (n : ℕ) := ∑ j ∈ Finset.range n, f j

theorem total_step (f : ℕ → ℕ) (n : ℕ) : total f (n+1) = total f n + f n :=
  Finset.sum_range_succ f n

theorem total_mono (f : ℕ → ℕ) (h : i ≤ n) : total f i ≤ total f n :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

structure Prefix (r : ℕ) (σ : Store) (f : ℕ → ℕ) (i : ℕ) (τ : Store) : Prop where
  frame : Frame r σ τ
  sum : τ r = total f i
  index : τ (r+1) = i

variable {f : ℕ → ℕ}

theorem start_state (f : ℕ → ℕ) (σ : Store) (hi : r+2 < 100) :
    Prefix r σ f 0 ((start r).eval σ) := by
  simp only [start,eval_seq,eval_assign,Expr.eval]
  refine ⟨(frame_write σ 0 le_rfl (by omega : r < 100)).trans
    (frame_write _ _ (by omega) (by omega)),?_,by simp⟩
  simp [total,writeReg]

theorem next_state (h : Prefix r σ f i τ) (hi : r+2 < 100)
    (v : τ (r+2) = f i) : Prefix r σ f (i+1) ((accumulate r).eval τ) := by
  simp only [accumulate,eval_seq,eval_assign,Expr.eval]
  refine ⟨h.frame.trans ((frame_write τ _ le_rfl (by omega : r < 100)).trans
    (frame_write _ _ (by omega) (by omega))),?_,?_⟩
  · simp [total_step,h.sum,v,writeReg]
  simp [h.index,writeReg]

theorem add_bound (h : Prefix r σ f i τ) (hb : 100 ≤ B) (hi : r+2 < 100)
    (v : τ (r+2) = f i) (a : i < n) (b : n ≤ B) (c : total f n ≤ B) :
    ProgramBoundedIn B τ (accumulate r) := by
  have d := (total_mono f (show i+1 ≤ n from a)).trans c
  rw [total_step] at d
  simp [accumulate,ProgramBoundedIn,ExprBoundedIn,Expr.eval,h.sum,v,h.index,writeReg]
  omega

theorem Prefix.refresh (h : Prefix r σ f i τ) (e : Frame (r+2) τ υ) : Prefix r σ f i υ :=
  ⟨h.frame.trans (e.less (by omega)),(e _ (.inl (by omega))).trans h.sum,
    (e _ (.inl (by omega))).trans h.index⟩

end FccHP.Machine
