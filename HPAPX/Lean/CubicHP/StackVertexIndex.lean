module

public import CubicHP.StackCodeCounts

/-! Keep vertex parts separate and list all six endpoints of every edge record in the original order. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Coding

open Computability NPComplete.CookLevin CubicHP.Code
variable {U R : Type} {k : U → R} {x : U → Tape} {r g i : U → ℕ}

variable {d : U → Graphs.Data} {e : ∀ u, Fin (d u).n}

def vertex : Vertex → ℕ
  | .A a => 3*a
  | .B b => 3*b+1
  | .C c => 3*c+2

theorem vertex_inj : Function.Injective vertex := by
  intro u v h
  cases u <;> cases v <;> simp only [vertex] at h <;> first | omega | (congr 1; omega)

theorem endpoint (a : Graphs.Emits k x d) (b : Count k x (fun u => (e u).val))
    (s : Option Side) (v : Bool) :
    Count k x (fun u => vertex ((d u).edges.endpoint s (e u) v)) := by
  have three := Count.const k x 3
  have ab := a.ab (i := e) b
  have ac := a.ac (i := e) b
  have bc := a.bc (i := e) b
  rcases s with _|(_|_) <;> cases v
  · exact three.mul (Slices.pairLeft ac)
  · exact (three.mul (Slices.pairRight ac)).add (.const _ _ 2)
  · exact three.mul (Slices.pairLeft ab)
  · exact (three.mul (Slices.pairRight ab)).succ
  · exact (three.mul (Slices.pairLeft bc)).succ
  · exact (three.mul (Slices.pairRight bc)).add (.const _ _ 2)

def record (v : Vertex) := unary (vertex v)

theorem vertices (a : Graphs.Emits k x d) :
    Table k x (fun u => (d u).edges.endpoints.map record) := by
  simp only [Graph.endpoints,List.map_flatMap,List.map_cons,List.map_nil]
  apply Table.blocks a.len
  intro W f z j src idx
  have base : Graphs.Emits _ _ (fun w => d (f w)) := src.trans (Fast.pull a f)
  have one (s : Option Side) (v : Bool) :
      Table _ _ (fun w => [record ((d (f w)).edges.endpoint s (j w) v)]) :=
    Table.single (endpoint base (e := j) idx s v)
  have two (s : Option Side) := (one s false).append (one s true)
  exact ((two none).append (two (some .AB))).append (two (some .BC))

end CubicHP.Machine.Stack.Coding
