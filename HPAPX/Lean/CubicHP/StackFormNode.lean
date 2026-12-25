module

public import CubicHP.StackFormSteps

/-! Encode one form call and order its two child inputs as duplicate pairs. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x y z : U → Tape} {d : U → ℕ}

variable {i j : U → ℕ}

structure Call where
  base : ℕ
  depth : ℕ
  z : Tape
  r : Tape
  s : Tape
  width : z.length = 2^(base + depth)
  left : r.length = 2^base
  right : s.length = 2^base

namespace Call
variable {a : Call}

def input (a : Call) :=
  pairBits (unary a.base) (pairBits a.z (pairBits a.r a.s))

def out (a : Call) := form a.base a.depth a.z a.r a.s

theorem out_size (a : Call) : a.out.length = 2^a.base :=
  form_size a.width a.left a.right

theorem before (p : 0 < a.depth) :
    a.z.length = 2^(a.base+(a.depth-1+1)) := by
  rw [Nat.sub_add_cancel p,a.width]

def coeff (a : Call) (t : Fin 4) :=
  let d := a.depth-1
  let v := adjustBits a.base d a.z
  if t.val < 2 then lo (a.base+d) v else hi (a.base+d) v

theorem coeff_size (p : 0 < a.depth) (t : Fin 4) :
    (a.coeff t).length = 2^(a.base+(a.depth-1)) := by
  obtain ⟨l,r⟩ := adjust_size (before p)
  simp only [coeff]
  split <;> assumption

def child (a : Call) (t : Fin 4) : Call :=
  if p : 0 < a.depth then
    ⟨a.base,a.depth-1,a.coeff t,nextR a.base a.r a.s,nextS a.base a.r a.s,coeff_size p t,
      (next_size a.left a.right).1,(next_size a.left a.right).2⟩
  else a

theorem child_level (a : Call) (t : Fin 4) : (a.child t).depth = a.depth-1 := by
  rw [child]
  split <;> simp_all

theorem child_base (a : Call) (t : Fin 4) : (a.child t).base = a.base := by
  rw [child]
  split <;> rfl

theorem up (p : 0 < a.depth) :
    a.out = combine a.base a.r a.s (a.child 0).out (a.child 2).out := by
  simp only [out,child,dite_eq_left p]
  conv => lhs; rw [← Nat.sub_add_cancel p,form]
  rfl

theorem length (a : Call) :
    a.input.length = 2*a.base+1+(2*2^(a.base+a.depth)+1+(2*2^a.base+1+2^a.base)) := by
  simp only [input,pairBits_length,unary_length,a.width,a.left,a.right]

end Call

def formJobs : Quad.Jobs Call where
  level := Call.depth
  input := Call.input
  answer := Call.out
  child := Call.child
  lower := Call.child_level
  small a t := by
    rw [Call.length,Call.length,Call.child_level,Call.child_base]
    have le := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.add_le_add_left (Nat.sub_le a.depth 1) a.base)
    omega
  short a := by rw [Call.out_size,Call.length]; omega

end CubicHP.Machine.Stack.BinaryTower
