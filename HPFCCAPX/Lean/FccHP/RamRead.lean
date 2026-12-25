module

public import FccHP.RamOps

/-! Bounds-check every read, including the address in an unselected branch. -/
@[expose] public section
namespace FccHP.Machine
open Scan Format NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i n : ℕ} {σ τ υ : Store} {e ρ : Env} {x y : Term}

theorem read_bound (t : Bool) (h : Loaded u a B σ) (hi : r < 100) :
    ProgramBoundedIn B σ (fetch t r) := by
  have len := h.len t
  have b := h.big
  have l := len_lt t
  have p := base_lt t
  have high := h.high t
  simp only [fetch,ProgramBoundedIn,ExprBoundedIn,Expr.eval,len]
  by_cases ok : σ r < (tape u a t).length <;> simp [ok] <;> omega

theorem read_ok (t : Bool) (h : Loaded u a B σ) (hi : r < 100) :
    Run B r σ (fetch t r) (cell (tape u a t) (σ r)) := by
  refine ⟨read_bound t h hi,?_,?_⟩
  · rw [fetch,eval_ifNZ]
    split <;> rw [eval_assign] <;> exact frame_write _ _ le_rfl hi
  simp only [fetch,eval_ifNZ,Expr.eval,h.len]
  by_cases ok : σ r < (tape u a t).length
  · simp [ok,Expr.eval,h.len,h.read t _ ok]
  simp [ok,cell,Expr.eval]

theorem bit (t : Bool) (hx : Compiles x) : Compiles (.bit t x) := by
  intro u a B r ρ e σ h l lo hi hb
  rw [width] at hi
  rw [Term.charge] at hb
  have p := hx h l lo hi (by omega)
  have q := read_ok t (h.keep p.frame lo) (by omega : r < 100)
  rw [compile]
  refine ⟨⟨p.bounded,q.bounded⟩,?_,?_⟩
  · rw [eval_seq]; exact p.frame.trans q.frame
  rw [eval_seq,q.value,p.value]
  rfl

end FccHP.Machine
