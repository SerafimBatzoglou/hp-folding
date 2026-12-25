module

public import CubicHP.StackTabulate
public import CubicHP.LayoutThreshold

/-! Serializing layout rows with two unary addresses and four truth-table bits. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Layout

open Clause Wires.Layout NPComplete.CookLevin
variable {U V R : Type} {k : U → R} {x : U → Tape}

abbrev Op := Bit → Bit → Bit

def truth (f : Op) : Tape :=
  [decide (f 0 0 = 1),decide (f 0 1 = 1),decide (f 1 0 = 1),decide (f 1 1 = 1)]

def encode (g : Wires.Layout.Row) : Tape :=
  pairBits (unary g.left) (pairBits (unary g.right) (truth g.op))

def Gates (k : U → R) (x : U → Tape) (f : U → Op) :=
  ∀ i j, Fast k x (fun u => [decide (f u i j = 1)])

variable {f : U → Op} {g : U → Wires.Layout.Row}

theorem Gates.const (k : U → R) (x : U → Tape) (p : Op) :
    Gates k x (fun _ => p) := fun _ _ => Fast.const _ _ _

theorem Gates.boolean {op : U → Bool → Bool → Bool}
    (h : ∀ a b, Fast k x (fun u => [op u a b])) :
    Gates k x (fun u => operation (op u)) := by
  intro i j
  apply (h (decide (i = 1)) (decide (j = 1))).congr
  intro u
  simp [operation,Wires.flag]

theorem Gates.bits (h : Gates k x f) : Fast k x (fun u => truth (f u)) :=
  (h 0 0).cons ((h 0 1).cons ((h 1 0).cons (h 1 1)))

theorem Gates.of_bits (h : Fast k x (fun u => truth (f u))) : Gates k x f := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact h.inspect (fun o => o.getD false)
  · exact h.tail.inspect (fun o => o.getD false)
  · exact h.tail.tail.inspect (fun o => o.getD false)
  · exact h.tail.tail.tail

theorem record (l : Count k x (fun u => (g u).left)) (r : Count k x (fun u => (g u).right))
    (op : Gates k x (fun u => (g u).op)) :
    Fast k x (fun u => encode (g u)) := Fast.pair l (Fast.pair r op.bits)

theorem unpack (h : Fast k x (fun u => encode (g u))) :
    Count k x (fun u => (g u).left) ∧ Count k x (fun u => (g u).right) ∧
    Gates k x (fun u => (g u).op) :=
  ⟨h.first,h.second.first,Gates.of_bits h.second.second⟩

end CubicHP.Machine.Stack.Layout
