module

public import CubicHP.StackMatchingVote

/-! Tabulate all triples and read their coordinates and side size from binary tape. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Triples

open NPComplete.CookLevin Clause

structure Data where
  count : ℕ
  side : ℕ
  atRow : Patch.System count side

def tripleBits {n : ℕ} (v : Fin 3 → Fin n) :=
  pairBits (unary (v 0).val) (pairBits (unary (v 1).val) (unary (v 2).val))

def encode (d : Data) :=
  pairBits (unary d.side) (tableBits (List.ofFn (fun i => tripleBits (d.atRow i))))

def toData {l m : ℕ} (F : Formula l m) : Data :=
  ⟨triples l,size l,system (cycle F)⟩

def Emits {U R : Type} (k : U → R) (x : U → Tape) (d : U → Data) :=
  Fast k x (fun u => encode (d u))

variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Data}

theorem Emits.side (h : Emits k x d) : Count k x (fun u => (d u).side) := Fast.first h

theorem Emits.table (h : Emits k x d) :
    Table k x (fun u => List.ofFn (fun i => tripleBits ((d u).atRow i))) := Fast.second h

theorem Emits.count (h : Emits k x d) : Count k x (fun u => (d u).count) := h.table.ofFn_len

theorem Emits.get (h : Emits k x d) {i : ∀ u, Fin (d u).count}
    (a : Count k x (fun u => (i u).val)) (j : Fin 3) :
    Count k x (fun u => ((d u).atRow (i u) j).val) := by
  have r := h.table.get i a
  fin_cases j
  · exact r.first
  · exact r.second.first
  · exact r.second.second

theorem emit {l m : U → ℕ} {F : ∀ u, Formula (l u) (m u)} (h : Forms.Ready k x F) :
    Emits k x (fun u => toData (F u)) := by
  have n := h.len.mul (.const _ _ 3)
  have b := n.mul (.const _ _ 2)
  apply Fast.pair b
  apply Table.ofFn (b.add (n.add (b.mul (.const _ _ 2))))
  intro V f z i src idx
  have t := (h.pull (f := f) src).token (i := i) idx
  exact Fast.pair (t 0) (Fast.pair (t 1) (t 2))

end CubicHP.Machine.Stack.Triples
