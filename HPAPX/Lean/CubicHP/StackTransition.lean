module

public import CubicHP.StackSide

/-! A single stack program reads the supported control and top cell, then emits the next configuration or the final result. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Simulate

open NPComplete.CookLevin Sim
variable {M : Computer}

namespace Row
noncomputable def encode (c : Row M) :=
  pairBits (label c.q) (pairBits (side c.l) (side c.r))

theorem length (c : Row M) :
    c.encode.length ≤ 2*Fintype.card (State M) + 6*c.size + 5 := by
  have := label_size c.q
  simp only [encode,pairBits_length,side_size,size]
  omega

noncomputable def answer (c : Row M) : Tape :=
  match c.cmd with
  | none => false :: bits c.r
  | some (q,j) => true :: (c.act q j).encode

theorem live (c : Row M) (e : c.cmd ≠ none) : c.answer = true :: c.next.encode := by
  unfold answer next
  cases h : c.cmd with
  | none => contradiction
  | some a => rfl

theorem done (c : Row M) (e : c.cmd = none) : c.answer = false :: bits c.r := by
  rw [answer,e]

end Row

variable {U R : Type} {k : U → R} {x : U → Tape} {c : U → Row M}

def Readable (k : U → R) (x : U → Tape) (c : U → Row M) :=
  Fast k x (fun u => (c u).encode)

namespace Readable

theorem input_fast (M : Computer) (k : U → R) (x : U → Tape) :
    Readable k x (fun u => input M (x u)) :=
  (Fast.const k x (label (input M []).q)).pair
    ((Fast.const k x (side [])).pair (load k x))

theorem control (h : Readable k x c) :
    Fast k x (fun u => label (c u).q) := Fast.first h

theorem left (h : Readable k x c) :
    Access k x (fun u => (c u).l) := Fast.first (Fast.second h)

theorem right (h : Readable k x c) :
    Access k x (fun u => (c u).r) := Fast.second (Fast.second h)

theorem move (h : Readable k x c) (q : State M) (j : Turing.TM0.Stmt Symbol) :
    Readable k x (fun u => (c u).act q j) := by
  have t := Fast.const k x (label q)
  match j with
  | .move .left => exact t.pair (Fast.pair h.left.tail (h.right.prepend h.left.top))
  | .move .right => exact t.pair (Fast.pair (h.left.prepend h.right.top) h.right.tail)
  | .write b => exact t.pair (Fast.pair h.left (h.right.tail.addFixed b))

theorem fixed (h : Readable k x c) (d : Command M) (e : ∀ u, (c u).cmd = d) :
    Fast k x (fun u => (c u).answer) := by
  cases d with
  | none =>
    exact ((Fast.const k x [false]).append h.right.data).congr fun u =>
      ((c u).done (e u)).symm
  | some z =>
    obtain ⟨q,j⟩ := z
    apply ((Fast.const k x [true]).append (h.move q j)).congr
    intro u
    rw [Row.answer,e]
    rfl

noncomputable def name (a : State M × Symbol) := pairBits (label a.1) (letter a.2)

theorem inj : Function.Injective (name (M := M)) := by
  intro u v e
  obtain ⟨a,b⟩ := pairBits_inj e
  exact Prod.ext (label_inj a) (letter_inj b)

theorem step (h : Readable k x c) : Fast k x (fun u => (c u).answer) := by
  let val := fun u => ((c u).q,(c u).r.headI)
  have a : Fast k x (fun u => name (val u)) := h.control.pair h.right.top
  apply Fast.casesOf inj a
  intro z
  have sub : Readable (fun w : {u // val u = z} => k w.val) (fun w => x w.val)
      (fun w => c w.val) := Fast.pull h Subtype.val
  apply sub.fixed (order M z.1 z.2)
  exact fun w => congrArg (fun a : State M × Symbol => order M a.1 a.2) w.property

end Readable

end CubicHP.Machine.Stack.Simulate
