module

public import CubicHP.StackBlocks

/-! Compute each address and predicate from a materialized circuit, including the terminal constraint. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Layout

open Clause Wires.Layout NPComplete.CookLevin
variable {U V R : Type} {k : U → R} {x : U → Tape}

variable {b : U → Wires.Layout.Block} {n j : U → ℕ}

def sentinel (a : Wires.Layout.Block) : Wires.Layout.Row := ⟨a.out,a.out,fun _ _ => 0⟩
def lookup (a : Wires.Layout.Block) (i : ℕ) := a.rows[i]?.getD (sentinel a)

theorem Emits.lookup (h : Emits k x b) (i : Count k x j) :
    Fast k x (fun u => encode (Layout.lookup (b u) (j u))) := by
  have z := record (g := fun u => sentinel (b u)) h.out h.out (Gates.const _ _ _)
  apply ((i.succ.le h.len).guard (h.rows.read i) z).congr
  intro u
  by_cases e : j u < (b u).rows.length
  · simp [Layout.lookup,e]
  · simp [Layout.lookup,e]

theorem Emits.port (h : Emits k x b) (i : Count k x j) (base : Count k x n)
    (d : Fin 3) :
    Count k x (fun u => Wires.Layout.port (n u) (b u) (j u) d) := by
  obtain ⟨l,r,_⟩ := unpack (g := fun u => Layout.lookup (b u) (j u)) (h.lookup i)
  fin_cases d
  · apply l.congr
    intro u
    unfold Wires.Layout.port Layout.lookup
    cases (b u).rows[j u]? <;> rfl
  · apply r.congr
    intro u
    unfold Wires.Layout.port Layout.lookup
    cases (b u).rows[j u]? <;> rfl
  · apply Fast.congr ((i.succ.le h.len).guard (base.add i) h.out)
    intro u
    by_cases e : j u < (b u).rows.length
    · simp [Wires.Layout.port,e]
    · simp [Wires.Layout.port,e]

theorem Emits.check (h : Emits k x b) (i : Count k x j) (z : Assignment 3) :
    Fast k x (fun u => [Wires.Layout.check (b u) (j u) z]) := by
  obtain ⟨_,_,g⟩ := unpack (g := fun u => Layout.lookup (b u) (j u)) (h.lookup i)
  have p := g (z 0) (z 1)
  have test := p.map (fun v => decide (v = decide (z 2 = 1)))
  apply ((i.succ.le h.len).guard test (Fast.const k x [decide (z 0 = 1)])).congr
  intro u
  have eq (a c : Bit) : decide (decide (a=1) = decide (c=1)) = decide (a=c) := by
    fin_cases a <;> fin_cases c <;> rfl
  by_cases e : j u < (b u).rows.length
  · simp only [List.map_cons,List.map_nil,eq,Layout.lookup,Wires.Layout.check,
      List.getElem?_eq_getElem e,Option.getD_some,show j u+1 ≤ (b u).rows.length from e,
      decide_true,ite_true]
  · simp [Wires.Layout.check,e]

end CubicHP.Machine.Stack.Layout
