module

public import FccHP.StreamAppend

/-! Reserve a buffer beyond both input arrays and keep the two original lengths and addresses. -/
@[expose] public section
namespace FccHP.Stream
open Scan Format Machine NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i j n : ℕ} {σ τ υ : Store} {f : ℕ → ℕ} {p : Program}

def room (σ : Store) := (σ 1+σ 3)+(σ 5+σ 4)

def reserve := Program.seq (.assign 0 (.add (.add (.reg 1) (.reg 3)) (.add (.reg 5) (.reg 4))))
  (.assign 7 (.reg 0))

theorem reserve_ok (hi : room σ ≤ B) (b : 100 ≤ B) : ProgramBoundedIn B σ reserve := by
  unfold room at hi
  simp only [reserve,ProgramBoundedIn,ExprBoundedIn,Expr.eval]
  omega

theorem room_le (h : Loaded u a B σ) : 100 ≤ room σ ∧ room σ ≤ B+B := by
  have x := h.high false
  have y := h.high true
  have z := h.low false
  rw [← h.len false] at x
  rw [← h.len true] at y
  simp only [base,lengthReg,Bool.false_eq_true,↓reduceIte] at x y z
  unfold room
  omega

theorem reserved (σ : Store) :
    reserve.eval σ 0 = room σ ∧ reserve.eval σ 7 = room σ ∧
    ∀ j, j ≠ 0 → j ≠ 7 → reserve.eval σ j = σ j := by
  simp only [reserve,eval_seq,eval_assign,Expr.eval,writeReg,room]
  refine ⟨by simp,by simp,?_⟩
  intro j x y; simp [x,y]

theorem input_safe (h : Loaded u a s σ) (b : s ≤ B)
    (e : Segment (room σ) (reserve.eval σ) f i τ) : Loaded u a B τ := by
  have k (j : ℕ) (l : 0 < j) (w : j < 7) : τ j = σ j :=
    (e.reg j (by omega)).trans ((reserved _).2.2 _ (by omega) (by omega))
  have p (t : Bool) : τ (base t) = σ (base t) := k _ (by cases t <;> decide) (by cases t <;> decide)
  refine ⟨h.big.trans b,fun t => (k _ (by cases t <;> decide) (by cases t <;> decide)).trans
    (h.len t),?_,?_,?_⟩
  · intro t; rw [p]; exact h.low _
  · intro t; rw [p]; exact (h.high _).trans b
  intro t j v
  rw [p]
  have lo := h.low t
  have lt : σ (base t)+j < room σ := by
    rw [← h.len t] at v
    unfold room
    cases t <;> simp [base,lengthReg] at v ⊢ <;> omega
  rw [e.other _ (by omega) (Or.inl lt),(reserved _).2.2 _ (by omega) (by omega),h.read t _ v]

end FccHP.Stream
