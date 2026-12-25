module

public import CubicHP.StackFindFirst

/-! Shared input to word emission and extraction. The program reads one endpoint letter or packet position. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Slices

open Spell

structure Plan where
  graph : Graphs.Data
  M : ℕ
  w : ℕ
  pos : 0 < w
  name : Vertex → Name M w

abbrev Packet (d : Plan) := Fin d.graph.n × Fin d.M
def Plan.word (d : Plan) := d.graph.edges.word d.name
def Plan.tag (d : Plan) (s : Option Side) (b : Bool) (p : Packet d) :=
  d.name (d.graph.edges.endpoint s p.1 b) p.2
def Plan.dataAt (d : Plan) (s : Side) (p : Packet d) : Idx d.word :=
  d.graph.edges.dataId d.name s p
def Plan.returnAt (d : Plan) (p : Packet d) : Idx d.word :=
  d.graph.edges.returnId d.name d.pos p

variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

structure Index (k : U → R) (x : U → Tape) (d : U → Plan) (a : ∀ u, Packet (d u)) : Prop where
  edge : Count k x (fun u => (a u).1.val)
  packet : Count k x (fun u => (a u).2.val)

theorem Index.take {a : ∀ u, Packet (d u)} {W : Type} {y : W → Tape}
    (i : Index k x d a) (g : W → U) (h : Fast (fun w => k (g w)) y (fun w => x (g w))) :
    Index (fun w => k (g w)) y (fun w => d (g w)) (fun w => a (g w)) :=
  ⟨h.trans (i.edge.pull g),h.trans (i.packet.pull g)⟩

structure Tags (k : U → R) (x : U → Tape) (d : U → Plan) : Prop where
  graph : Graphs.Emits k x (fun u => (d u).graph)
  packets : Count k x (fun u => (d u).M)
  width : Count k x (fun u => (d u).w)
  letter : ∀ (W : Type) (g : W → U) (z : W → Tape) (a : ∀ w, Packet (d (g w)))
    (j : ∀ w, Fin (d (g w)).w) (s : Option Side) (b : Bool),
    Fast (fun w => k (g w)) z (fun w => x (g w)) →
    Index (fun w => k (g w)) z (fun w => d (g w)) a →
    Count (fun w => k (g w)) z (fun w => (j w).val) →
    Fast (fun w => k (g w)) z (fun w => [(d (g w)).tag s b (a w) (j w)])

structure Layout (k : U → R) (x : U → Tape) (d : U → Plan) : Prop extends Tags k x d where
  dataPos : ∀ (W : Type) (g : W → U) (z : W → Tape) (a : ∀ w, Packet (d (g w))) (s : Side),
    Fast (fun w => k (g w)) z (fun w => x (g w)) →
    Index (fun w => k (g w)) z (fun w => d (g w)) a →
    Count (fun w => k (g w)) z (fun w => ((d (g w)).dataAt s (a w)).val)
  returnPos : ∀ (W : Type) (g : W → U) (z : W → Tape) (a : ∀ w, Packet (d (g w))),
    Fast (fun w => k (g w)) z (fun w => x (g w)) →
    Index (fun w => k (g w)) z (fun w => d (g w)) a →
    Count (fun w => k (g w)) z (fun w => ((d (g w)).returnAt (a w)).val)

end CubicHP.Machine.Stack.Slices
