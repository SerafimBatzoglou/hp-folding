module

public import CubicHP.StackTests
public import CubicHP.StackPorts

/-! Generate the full ternary constraint system and source projection from binary gate records. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Amplify Wires.Layout

def problemBits (p : Problem) :=
  pairBits (unary p.vars) (tableBits (List.ofFn (testBits p)))

def Supplies {U R : Type} (k : U → R) (x : U → Tape) (p : U → Problem) :=
  Fast k x (fun u => problemBits (p u))

variable {U R : Type} {k : U → R} {x : U → Tape} {p : U → Problem}
    {n : U → ℕ} {c : ∀ u, Circuit (n u)}

theorem Supplies.vars (h : Supplies k x p) : Count k x (fun u => (p u).vars) :=
  Fast.first h

theorem Supplies.table (h : Supplies k x p) :
    Table k x (fun u => List.ofFn (testBits (p u))) :=
  Fast.second h

theorem Supplies.rows (h : Supplies k x p) : Count k x (fun u => (p u).rows) :=
  h.table.ofFn_len

theorem Supplies.access (h : Supplies k x p)
    (j : ∀ u, Fin (p u).rows) (i : Count k x (fun u => (j u).val)) :
    (∀ d, Count k x (fun u => ((p u).data.address (j u) d).val)) ∧
    (∀ z, Fast k x (fun u => [(p u).data.accepts (j u) z])) :=
  Fast.readTest (p := p) (j := j) (h.table.get j i)

theorem Layout.Emits.compiled (h : Layout.Emits k x (fun u => lower (c u)))
    (b : Count k x n) :
    Supplies k x (fun u => (c u).compile.problem) := by
  have a := b.add h.len
  have vars := a.congr (m := fun u => (c u).compile.problem.vars) fun u => by
    rw [size,(c u).counts.2]
  have rows := h.len.succ.congr (m := fun u => (c u).compile.problem.rows) fun u => by
    rw [size,(c u).counts.1]
  apply Fast.pair vars
  apply Table.ofFn rows
  intro V f z j src i
  have g : Layout.Emits (fun v => k (f v)) z (fun v => lower (c (f v))) :=
    src.trans (h.pull f)
  have base : Count (fun v => k (f v)) z (fun v => n (f v)) := src.trans (b.pull f)
  apply Fast.testBits (p := fun v => (c (f v)).compile.problem) (j := j)
  · intro d
    apply ((base.add g.len).sub (g.port i base d).succ).congr
    intro v
    rw [index ((c (f v)).compile.problem.data.address (j v) d),(Wires.Layout.compiled _ (j v)).1 d,size,(c (f v)).counts.2]
  · intro w
    exact (g.check i w).congr fun v =>
      congrArg (fun t => [t]) ((Wires.Layout.compiled _ (j v)).2 w).symm

theorem Layout.Emits.input (h : Layout.Emits k x (fun u => lower (c u)))
    {i : ∀ u, Fin (n u)} (b : Count k x (fun u => (i u).val)) :
    Count k x (fun u => ((c u).compile.input (i u)).val) := by
  apply (b.add h.len).congr
  intro u
  rw [size,index ((c u).compile.input (i u)),Wires.Layout.input,(c u).counts.2]
  unfold Wires.Layout.slot
  omega

end CubicHP.Machine.Stack
