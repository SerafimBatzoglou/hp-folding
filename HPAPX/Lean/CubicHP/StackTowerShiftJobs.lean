module

public import CubicHP.StackTowerShift

/-! Compute the generator action by visiting one high half per level. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x y z : U → Tape} {d : U → ℕ}

structure Block where
  depth : ℕ
  val : Tape
  size : val.length = 2^depth

def Block.next (a : Block) : Block :=
  if p : 0 < a.depth then
    ⟨a.depth-1,hi (a.depth-1) a.val,(lengths (d := a.depth-1)
      (show a.val.length = 2^(a.depth-1+1) by rw [Nat.sub_add_cancel p,a.size])).2⟩
  else a

theorem Block.next_high {a : Block} (p : 0 < a.depth) :
    a.next.val = hi (a.depth-1) a.val := by rw [next,dite_eq_left p]

theorem Block.next_depth (a : Block) :
    a.next.depth = a.depth - 1 := by
  rw [next]
  split <;> simp_all

def shiftJobs : Quad.Jobs Block where
  level := Block.depth
  input := Block.val
  answer a := shift a.depth a.val
  child a _ := a.next
  lower a _ := a.next_depth
  small a _ := by
    rw [a.next.size,a.size,a.next_depth]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  short a := by rw [shift_len _ _ a.size,a.size]

theorem Block.step {a : Block} (p : 0 < a.depth) :
    shift a.depth a.val =
      hi (a.depth-1) a.val ++ plus (lo (a.depth-1) a.val) (shift a.next.depth a.next.val) := by
  rw [a.next_depth,next_high p]
  conv => lhs; rw [← Nat.sub_add_cancel p,shift]

theorem Block.sides (a : U → Block) (p : ∀ u, 0 < (a u).depth)
    (n : Count k x (fun u => (a u).depth)) (v : Fast k x (fun u => (a u).val)) :
    Fast k x (fun u => lo ((a u).depth-1) (a u).val) ∧
    Fast k x (fun u => hi ((a u).depth-1) (a u).val) :=
  halve v n.pred (fun u => by rw [Nat.sub_add_cancel (p u),(a u).size])

theorem shiftPrograms : Quad.Programs shiftJobs where
  down a p n v _ := by
    change ∀ u, 0 < (a u).depth at p
    exact (Block.sides a p n v).2.congr fun u => (Block.next_high (p u)).symm
  leaf a p v := v.congr fun u => by
    change ∀ u, (a u).depth = 0 at p
    change (a u).val = shift (a u).depth (a u).val
    rw [p,shift]
  up a p n v h := by
    change ∀ u, 0 < (a u).depth at p
    obtain ⟨l,r⟩ := Block.sides a p n v
    apply (r.append (addFast l (h 0) ?_)).congr
    · exact fun u => (Block.step (p u)).symm
    intro u
    have e := (a u).size
    have z : (a u).val.length = 2^((a u).depth-1+1) := by rw [Nat.sub_add_cancel (p u),e]
    exact (lengths z).1.trans (((shift_len _ _ (a u).next.size).trans
      (congrArg (2^·) (a u).next_depth)).symm)

end CubicHP.Machine.Stack.BinaryTower
