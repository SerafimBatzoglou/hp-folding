module

public import CubicHP.WireOr

/-! A head-centered tape interval shrinks by one on either side of each machine step. -/
@[expose] public section
namespace CubicHP.Sim

open Turing Wires Clause
abbrev Cell (n : ℕ) := Fin (2*n+1)
abbrev Key (M : Computer) := ↥M.S × Symbol
abbrev Pin (M : Computer) (n : ℕ) := ↥M.S ⊕ (Cell n × Symbol)

variable {n : ℕ}
def offset (i : Cell n) : ℤ := i.val - (n:ℤ)
def head (n : ℕ) : Cell n := ⟨n,by omega⟩
def left (i : Cell n) : Cell (n+1) := ⟨i.val,by omega⟩
def middle (i : Cell n) : Cell (n+1) := ⟨i.val+1,by omega⟩
def right (i : Cell n) : Cell (n+1) := ⟨i.val+2,by omega⟩

@[simp] theorem center (n : ℕ) : offset (head n) = 0 := by simp [offset,head]
@[simp] theorem prev (i : Cell n) : offset (left i) = offset i - 1 := by
  simp only [offset,left]; omega
@[simp] theorem stay (i : Cell n) : offset (middle i) = offset i := by
  simp only [offset,middle]; omega
@[simp] theorem succ (i : Cell n) : offset (right i) = offset i + 1 := by
  simp only [offset,right]; omega

variable (M : Computer)
def anchor (n : ℕ) : Pin M n := .inr (head n,none)

def window (n : ℕ) (c : Config M) : Pin M n → Bit
  | .inl q => flag (c.q = q.val)
  | .inr (i,s) => flag (c.Tape.nth (offset i) = s)

def enabled (n : ℕ) (k : Key M) : Expr (Pin M n) :=
  Expr.both (.var (.inl k.1)) (.var (.inr (head n,k.2)))

theorem at_key (n : ℕ) (k : Key M) (c : Config M) :
    (enabled M n k).eval (window M n c) = 1 ↔ c.q = k.1.val ∧ c.Tape.head = k.2 := by
  simp [enabled,Expr.both,Expr.eval,window,Tape.nth_zero]

def output (k : Key M) : Pin M n → Expr (Pin M (n+1))
  | .inl q =>
    let r := match M.M k.1.val k.2 with
      | none => k.1.val
      | some (r,_) => r
    Expr.lit (anchor M _) (flag (r = q.val))
  | .inr (i,s) =>
    match M.M k.1.val k.2 with
    | none => .var (.inr (middle i,s))
    | some (_,.move .left) => .var (.inr (left i,s))
    | some (_,.move .right) => .var (.inr (right i,s))
    | some (_,.write a) =>
      if offset i = 0 then Expr.lit (anchor M _) (flag (a = s))
      else .var (.inr (middle i,s))

theorem output_cost (k : Key M) (w : Pin M n) : (output M k w).cost ≤ 1 := by
  rcases w with a | ⟨i,s⟩
  · exact le_rfl
  · rw [output]
    split <;> try exact Nat.zero_le _
    split <;> first | exact le_rfl | exact Nat.zero_le _

end CubicHP.Sim
