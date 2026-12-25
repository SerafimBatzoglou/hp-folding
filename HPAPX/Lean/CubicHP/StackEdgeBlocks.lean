module

public import CubicHP.StackEdgeLookup

/-! Split a global edge index into the exact private and shared blocks, with no positivity requirements. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Patches

open Amplify Patch
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Triples.Data}

variable (C : ∀ u, Covered (d u).atRow) {f : Patch.Table}

theorem outerBlock (h : Triples.Emits k x d) {e : ∀ u, Fin (3*((d u).side*2))}
    (a : Count k x (fun u => (e u).val)) (ok : Legal f) :
    Fast k x (fun u => pairBitsOf (Patch.pair (C u) f (finSumFinEquiv (.inr (e u))))) := by
  let p := fun u => finProdFinEquiv.symm (e u)
  let v := fun u => (finProdFinEquiv.symm (p u).2).1
  obtain ⟨b,c⟩ := Count.split_pair (i := e) a (h.side.mul (.const _ _ 2))
  have s : Selects k x (fun u => (p u).1) := Selects.of_count (Numbering.fin 3) b
  obtain ⟨r,t⟩ := Count.split_fixed (Numbering.fin 2)
    (n := fun u => (d u).side) (i := fun u => (p u).2) c
  apply ((s.pair t) (fun u z => pairBitsOf (Patch.pair (C u) f (number (.inr (z.1,v u,z.2)))))
    (fun z => rimEdge (v := v) C h r ok z.1 z.2)).congr
  intro u
  apply congrArg (fun j => pairBitsOf (Patch.pair (C u) f (finSumFinEquiv (.inr j))))
  change finProdFinEquiv ((p u).1,finProdFinEquiv (finProdFinEquiv.symm (p u).2)) = e u
  rw [Equiv.apply_symm_apply,Prod.mk.eta]
  exact finProdFinEquiv.apply_symm_apply _

theorem readPair (h : Triples.Emits k x d)
    {e : ∀ u, Fin (count (d u).count (d u).side 27)}
    (a : Count k x (fun u => (e u).val)) (ok : Legal f) :
    Fast k x (fun u => pairBitsOf (Patch.pair (C u) f (e u))) := by
  apply Fast.sumIndex (l := fun u => (d u).count*27) (m := fun u => 3*((d u).side*2))
    (i := e) (fun u j => pairBitsOf (Patch.pair (C u) f j)) (h.count.mul (.const _ _ 27)) a
  · intro W g j b
    exact innerBlock (d := fun w => d (g w)) (e := j) (fun w => C (g w)) (Fast.pull h g) b ok
  · intro W g j b
    exact outerBlock (d := fun w => d (g w)) (e := j) (fun w => C (g w)) (Fast.pull h g) b ok

end CubicHP.Machine.Stack.Patches
