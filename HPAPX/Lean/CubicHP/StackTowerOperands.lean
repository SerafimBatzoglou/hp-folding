module

public import CubicHP.StackTowerProduct

/-! Store a pair of exact-width operands at each node of the product tree. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x y z : U → Tape} {d : U → ℕ}

structure Operands where
  depth : ℕ
  a : Tape
  b : Tape
  sa : a.length = 2^depth
  sb : b.length = 2^depth

namespace Operands

variable {w : Operands}
theorem sizes (p : 0 < w.depth) :
    w.a.length = 2^(w.depth-1+1) ∧ w.b.length = 2^(w.depth-1+1) := by
  rw [Nat.sub_add_cancel p,w.sa,w.sb]
  exact ⟨rfl,rfl⟩

def next (w : Operands) (t : Fin 4) : Operands :=
  if p : 0 < w.depth then
    ⟨w.depth-1,leftPart (w.depth-1) w.a t,rightPart (w.depth-1) w.b t,
      left_len (sizes p).1 t,right_len (sizes p).2 t⟩
  else w

theorem next_depth (w : Operands) (j : Fin 4) : (w.next j).depth = w.depth - 1 := by
  rw [next]
  split <;> simp_all

def input (w : Operands) := pairBits w.a w.b
def out (w : Operands) := times w.depth w.a w.b

theorem out_len (w : Operands) : w.out.length = 2^w.depth :=
  times_len _ _ _ w.sa w.sb

theorem step (p : 0 < w.depth) :
    w.out = join (w.depth-1) (fun t => (w.next t).out) := by
  simp only [out,next,dite_eq_left p]
  conv => lhs; rw [← Nat.sub_add_cancel p,times]

theorem length (w : Operands) : w.input.length = 3*2^w.depth + 1 := by
  rw [input,pairBits_length,w.sa,w.sb]
  omega

end Operands

def productJobs : Quad.Jobs Operands where
  level := Operands.depth
  input := Operands.input
  answer := Operands.out
  child := Operands.next
  lower := Operands.next_depth
  small w j := by
    rw [Operands.length,Operands.length,Operands.next_depth]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) (Nat.sub_le ..))) _
  short w := by rw [Operands.length,Operands.out_len]; omega

end CubicHP.Machine.Stack.BinaryTower
