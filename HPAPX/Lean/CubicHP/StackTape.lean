module

public import CubicHP.StackCells

/-! One exact instruction on a canonical pair of finite tape halves with a supported state. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Simulate

open Sim NPComplete.CookLevin
open Turing (ListBlank)
variable {M : Computer}
abbrev State (M : Computer) := ↥M.S
abbrev Command (M : Computer) := Option (State M × Turing.TM0.Stmt Symbol)

def order (M : Computer) (q : State M) (a : Symbol) : Command M :=
  match h : M.M q.val a with
  | none => none
  | some (r,j) => some (⟨r,M.supports.2 h q.property⟩,j)

theorem order_spec (q : State M) (a : Symbol) :
    (order M q a).map (fun u => (u.1.val,u.2)) = M.M q.val a := by
  unfold order
  split <;> rename_i h <;> exact h.symm

structure Row (M : Computer) where
  q : State M
  l : Cells
  r : Cells

def input (M : Computer) (x : Tape) : Row M :=
  ⟨⟨default,M.supports.1⟩,[],tapeSymbols x⟩

namespace Row
variable (c : Row M)

def config : Config M := ⟨c.q.val,Turing.Tape.mk' (ListBlank.mk c.l) (ListBlank.mk c.r)⟩
def clean := Clean c.l ∧ Clean c.r
def size := c.l.length + c.r.length

def act (q : State M) : Turing.TM0.Stmt Symbol → Row M
  | .move .left => ⟨q,c.l.tail,add c.l.headI c.r⟩
  | .move .right => ⟨q,add c.r.headI c.l,c.r.tail⟩
  | .write b => ⟨q,c.l,add b c.r.tail⟩

def cmd := order M c.q c.r.headI
def next := match c.cmd with
  | none => c
  | some (q,j) => c.act q j

theorem next_clean (h : c.clean) : c.next.clean := by
  unfold next
  split
  · exact h
  next q j _ =>
    match j with
    | .move .left => exact ⟨h.1.tail,add_clean h.2 _⟩
    | .move .right => exact ⟨add_clean h.1 _,h.2.tail⟩
    | .write _ => exact ⟨h.1,add_clean h.2.tail _⟩

theorem next_size : c.next.size ≤ c.size+1 := by
  unfold next
  split
  · omega
  next q j _ =>
    have a := add_size c.r c.l.headI
    have b := add_size c.l c.r.headI
    match j with
    | .move .left | .move .right => simp only [size,act,List.length_tail]; omega
    | .write v =>
      have := add_size c.r.tail v
      simp only [size,act,List.length_tail] at *
      omega

theorem next_spec : c.next.config = Sim.tick M c.config := by
  have h : M.M c.q.val c.r.headI = c.cmd.map (fun u => (u.1.val,u.2)) :=
    (order_spec _ _).symm
  simp only [next,Sim.tick,config,Turing.TM0.step,Turing.Tape.mk'_head,ListBlank.head_mk,h]
  cases c.cmd with
  | none => rfl
  | some z =>
    obtain ⟨q,j⟩ := z
    match j with
    | .move .left | .move .right | .write _ =>
      simp [act,Turing.Tape.move_left_mk',Turing.Tape.move_right_mk',Turing.Tape.write_mk',
        ListBlank.head_mk,ListBlank.tail_mk,add_mk]

theorem stop (h : Turing.TM0.step M.M c.config = none) : c.cmd = none := by
  have hh := (step_eq_none_iff.mp h)
  change M.M c.q.val (ListBlank.mk c.r).head = none at hh
  rw [ListBlank.head_mk] at hh
  exact Option.map_eq_none_iff.mp ((order_spec _ _).trans hh)

end Row

end CubicHP.Machine.Stack.Simulate
