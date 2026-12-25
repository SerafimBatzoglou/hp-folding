module

public import CubicHP.StackWalkPorts

/-! Evaluate all independent splits at their actual endpoints and construct the full powered relation. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Walks

open Amplify PortWalk LongCode
variable {U R A B : Type} {k : U → R} {x : U → Tape}
  {V : U → Type} {v : ∀ u, Numbering (V u)}
  {S : ∀ u, System (V u) A B} {p : ∀ u, V u}

variable [Inhabited A] [Fintype A] [Fintype B] {d : ℕ}

theorem Ports.relation (h : Ports k x v S) (j : Count k x (Games.atIndex v p))
    (t : PortWalk.Tape A (steps d)) (i : Fin (steps d)) :
    Selects k x (fun u => ((S u).power d).rel (p u,t,i)) := by
  apply Selects.assemble
  intro z
  have all := Selects.assemble (y := fun u s => (S u).pass (p u) (List.ofFn t) s z.1 z.2)
    (fun s => h.pass j _ s z.1 z.2)
  exact all.map fun r => if ∀ s : Split d, index s = i → r s = 1 then 1 else 0

theorem Ports.edge (h : Ports k x v S) (a : Numbering A) (d : ℕ)
    (e : ∀ u, PortWalk.Graph.Trial (V u) A (steps d))
    (j : Count k x (Games.atIndex (fun u => trials (v u) a d) e)) :
    Games.Edge k x v (fun u => (S u).power d) e := by
  let b := ((Numbering.fin (steps d)).fn a).pair (Numbering.fin (steps d))
  let z := fun u => (trials (v u) a d).idx (e u)
  obtain ⟨left,right⟩ := Count.split_fixed b (n := fun u => (v u).n) (i := z) j
  have eq (u : U) : finProdFinEquiv.symm (z u) = ((v u).idx (e u).1,b.idx (e u).2) :=
    Equiv.symm_apply_apply _ _
  simp only [eq,Equiv.symm_apply_apply] at left right
  have i : Count k x (Games.atIndex v (fun u => (e u).1)) := left
  refine ⟨i,?_,?_⟩
  · exact right (fun u t => unary ((v u).idx
      ((S u).graph.arrive (e u).1 (List.ofFn t.1) t.2.val)).val)
      (fun t => (h.run i ((List.ofFn t.1).take (t.2.val+1))).1)
  · exact right.bind (f := fun u t => ((S u).power d).rel ((e u).1,t))
      fun t => h.relation i t.1 t.2

end CubicHP.Machine.Stack.Walks
