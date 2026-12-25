module

public import CubicHP.StackTriangleBits

/-! Test all 33 V faces at every gadget and return exactly the selection in the graph decoder. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Patches

open Amplify Patch
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Triples.Data}
    {t : ∀ u, Fin (d u).count} {v : ∀ u, Fin (d u).side}

variable {p : ∀ u, Pack (d u).count (d u).side}

theorem testFace (h : Triples.Emits k x d) (m : Fast k x (fun u => Graphs.triangles (p u)))
    (a : Count k x (fun u => (t u).val)) (j : Fin 33) :
    Fast k x (fun u => [decide (V (d u).atRow (t u) j ∈ p u)]) :=
  Graphs.member (p := p) (e := fun u => V (d u).atRow (t u) j) (length h 27) m
    (edge_at (t := t) h a j) (edge_at (t := t) h a (vab j)) (edge_at (t := t) h a (vbc j))

theorem testAll (h : Triples.Emits k x d) (m : Fast k x (fun u => Graphs.triangles (p u)))
    (a : Count k x (fun u => (t u).val)) :
    Fast k x (fun u => [decide (t u ∈ selected (d u).atRow (p u))]) := by
  have s : Selects k x (fun u j => decide (V (d u).atRow (t u) j ∈ p u)) :=
    Selects.assemble fun j => Selects.bit (testFace (t := t) (p := p) h m a j)
  apply (s.truth fun v => decide (∀ j, v j = true)).congr
  intro u
  simp [selected]

theorem choose (h : Triples.Emits k x d) (m : Fast k x (fun u => Graphs.triangles (p u))) :
    Fast k x (fun u => marks (selected (d u).atRow (p u))) := by
  apply Fast.marking h.count
  intro W f z j src idx
  exact testAll (d := fun w => d (f w)) (p := fun w => p (f w)) (t := j)
    (src.trans (Fast.pull h f)) (src.trans (m.pull f)) idx

end CubicHP.Machine.Stack.Patches
