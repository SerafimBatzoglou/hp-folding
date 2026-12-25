module

public import CubicHP.StackEdgeBlocks

/-! Binary edge tables in AB, BC, AC order and indexed access to all endpoints. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Graphs

open NPComplete.CookLevin Patches

structure Data where
  n : ℕ
  edges : Graph n

def row {n : ℕ} (G : Graph n) (i : Fin n) :=
  pairBits (pairBitsOf (G.ab i)) (pairBits (pairBitsOf (G.bc i)) (pairBitsOf (G.ac i)))

def encode (g : Data) := tableBits (List.ofFn (row g.edges))

def Emits {U R : Type} (k : U → R) (x : U → Tape) (g : U → Data) :=
  Fast k x (fun u => encode (g u))

variable {U R : Type} {k : U → R} {x : U → Tape} {g : U → Data}
    {i : ∀ u, Fin (g u).n}

theorem Emits.table (h : Emits k x g) :
    Table k x (fun u => List.ofFn (row (g u).edges)) := h

theorem Emits.len (h : Emits k x g) : Count k x (fun u => (g u).n) := h.table.ofFn_len

theorem Emits.ab (h : Emits k x g) (a : Count k x (fun u => (i u).val)) :
    Fast k x (fun u => pairBitsOf ((g u).edges.ab (i u))) := (h.table.get i a).first

theorem Emits.bc (h : Emits k x g) (a : Count k x (fun u => (i u).val)) :
    Fast k x (fun u => pairBitsOf ((g u).edges.bc (i u))) := (h.table.get i a).second.first

theorem Emits.ac (h : Emits k x g) (a : Count k x (fun u => (i u).val)) :
    Fast k x (fun u => pairBitsOf ((g u).edges.ac (i u))) := (h.table.get i a).second.second

def make (d : Triples.Data) (c : Patch.Covered d.atRow) : Data :=
  ⟨Patch.count d.count d.side 27, Patch.graph c⟩

theorem emit {d : U → Triples.Data} (c : ∀ u, Patch.Covered (d u).atRow)
    (h : Triples.Emits k x d) : Emits k x (fun u => make (d u) (c u)) := by
  apply Table.ofFn (Patches.length h 27)
  intro W f z j src idx
  have a : Triples.Emits _ _ (fun w => d (f w)) := src.trans (Fast.pull h f)
  have b {t : Patch.Table} (ok : Patch.Legal t) := readPair (d := fun w => d (f w)) (e := j) (fun w => c (f w)) a idx ok
  exact Fast.pair (b Patch.legal_ab) (Fast.pair (b Patch.legal_bc) (b Patch.legal_ac))

end CubicHP.Machine.Stack.Graphs
