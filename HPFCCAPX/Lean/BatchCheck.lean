import FccHP.GraphFamily

/-! Inspect actual numberings and projections at toy weight denominators. -/
open FccHP FccHP.Tripartite FccHP.Graded

namespace Fixture

def edges (i : Fin 4) := i.val+2
def labels (i : Fin 4) := 3*edges i

def component (i : Fin 4) : Tripartite (Fin (labels i)) (edges i) where
  ab x := let k := (x.val+edges i-1)%edges i
          have h : k < edges i := Nat.mod_lt _ (Nat.succ_pos _)
          (⟨k,by unfold labels; omega⟩,⟨edges i+k,by unfold labels; omega⟩)
  bc x := let k := edges i-1-x.val
          (⟨edges i+k,by unfold labels; omega⟩,⟨2*edges i+k,by unfold labels; omega⟩)
  ac x := (⟨x.val,by unfold labels; omega⟩,⟨2*edges i+x.val,by unfold labels; omega⟩)

def partialPack (a : BlockID 1 edges) : Selection (edges a.1) := fun x =>
  if (a.1.val+a.2.val+x.val)%3 == 0 then none else
    some (⟨(x.val+1)%edges a.1,Nat.mod_lt _ (Nat.succ_pos _)⟩,
      ⟨edges a.1-1-x.val,by omega⟩)

def describe {g : ℕ} (p : Option (Fin g × Fin g)) : String :=
  match p with
  | none => "- -"
  | some (x,y) => s!"{x.val} {y.val}"

end Fixture
open Fixture

def main : IO Unit := do
  let G := repeated 1 component
  let c := mergePack (edgeNumber 1 edges) partialPack
  for x in List.finRange (total 1 edges) do
    let a := (edgeNumber 1 edges).symm x
    let i := a.1.1
    let j := a.1.2
    let k := a.2
    let localChoice := localPack 1 edges c i j k
    let ab := G.ab x
    let bc := G.bc x
    let ac := G.ac x
    IO.println s!"{i} {j} {k} {ab.1} {ab.2} {bc.1} {bc.2} {ac.1} {ac.2} {describe (c x)} {describe localChoice}"
