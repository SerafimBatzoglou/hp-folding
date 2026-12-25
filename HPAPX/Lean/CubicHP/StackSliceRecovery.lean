module

public import CubicHP.StackSliceTriangle

/-! Construct each verified slice and return the exact mask of the original best-slice decoder. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Slices

open Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

variable {a b c : ∀ u, Packet (d u)} {f : ∀ u, Fold (d u).word}

variable {e : ∀ u, EdgeTriple (d u).graph.n} {i : ∀ u, Fin (d u).M}

def row (z : Plan) (y : Fold z.word) (j : Fin z.M) :=
  z.graph.edges.slice z.name z.pos y j

theorem member (t : Layout k x d) (h : Walks.Access k x f)
    (j : Count k x (fun u => (i u).val))
    (q : Count k x (Games.atIndex (fun u => Graphs.order (d u).graph.n) e)) :
    Fast k x (fun u => [decide (e u ∈ row (d u) (f u) (i u))]) := by
  obtain ⟨ac,ab,bc⟩ := Graphs.split (e := e) t.graph.len q
  have a := extract t h (a := fun u => ((e u).1,i u)) (b := fun u => ((e u).2.1,i u))
    (c := fun u => ((e u).2.2,i u)) ⟨ac,j⟩ ⟨ab,j⟩ ⟨bc,j⟩
  have b := triangle t.graph (e := e) ac ab bc
  apply (a.andBits b).congr
  intro u
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact (Graph.mem_slice (G := (d u).graph.edges) (name := (d u).name)
    (pos := (d u).pos) (f := f u) (i := i u) (t := e u)).symm

theorem slice (t : Layout k x d) (h : Walks.Access k x f)
    (j : Count k x (fun u => (i u).val)) :
    Fast k x (fun u => Graphs.triangles (row (d u) (f u) (i u))) := by
  have n := t.graph.len
  apply Fast.tabulateSet (v := fun u => Graphs.order (d u).graph.n) (n.mul (n.mul n))
  intro W g z q src idx
  exact member (t.take g src) (h.take g src) (i := fun w => i (g w)) (e := q)
    (src.trans (j.pull g)) idx

theorem recovery (t : Layout k x d) (h : Walks.Access k x f) :
    Fast k x (fun u => Graphs.triangles
      ((d u).graph.edges.recover (d u).name (d u).pos (f u))) := by
  have n := t.graph.len
  have read : Reads k x (fun u => Graphs.order (d u).graph.n)
      (fun u => row (d u) (f u)) := by
    intro W g z j src idx
    exact slice (t.take g src) (h.take g src) (i := j) idx
  apply (maximum (n.mul (n.mul n)) t.packets read).congr
  intro u
  exact congrArg Graphs.triangles (best_eq _ _ _ _ _)

end CubicHP.Machine.Stack.Slices
