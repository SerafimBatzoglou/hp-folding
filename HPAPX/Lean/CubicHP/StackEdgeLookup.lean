module

public import CubicHP.StackRimPair

/-! Generate both endpoints from an indexed triple or a boundary element and the fixed local edge table. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Patches

open Amplify Patch
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Triples.Data}
    {t : ∀ u, Fin (d u).count} {v : ∀ u, Fin (d u).side}

open NPComplete.CookLevin
variable (C : ∀ u, Covered (d u).atRow) {f : Patch.Table}

def pairBitsOf (p : ℕ × ℕ) := pairBits (unary p.1) (unary p.2)

theorem privateEdge (h : Triples.Emits k x d) (a : Count k x (fun u => (t u).val))
    (ok : Legal f) (i : Fin 27) :
    Fast k x (fun u => pairBitsOf (Patch.pair (C u) f (number (.inl (t u,i))))) := by
  simp only [inside _ ok]
  exact Fast.pair (corner_at (t := t) h a (f (inner i)).1)
    (corner_at (t := t) h a (f (inner i)).2)

theorem rimEdge (h : Triples.Emits k x d) (a : Count k x (fun u => (v u).val))
    (ok : Legal f) (i : Fin 3) (j : Fin 2) :
    Fast k x (fun u => pairBitsOf (Patch.pair (C u) f (number (.inr (i,v u,j))))) := by
  obtain ⟨b,eq,same⟩ := ok.outside (Patch.slot i j)
  have e (u : U) := outside (C u) ok (Patch.slot i j) b eq same (v u)
  simp only [slot_part,slot_bit] at e
  simp only [e]
  exact Fast.pair (shared (v := v) h 6 i a j) (shared (v := v) h 6 (part b) a (bit b))

theorem innerBlock (h : Triples.Emits k x d) {e : ∀ u, Fin ((d u).count*27)}
    (a : Count k x (fun u => (e u).val)) (ok : Legal f) :
    Fast k x (fun u => pairBitsOf (Patch.pair (C u) f (finSumFinEquiv (.inl (e u))))) := by
  obtain ⟨b,s⟩ := Count.split_fixed (Numbering.fin 27) (n := fun u => (d u).count) (i := e) a
  let t := fun u => (finProdFinEquiv.symm (e u)).1
  apply (s (fun u i => pairBitsOf (Patch.pair (C u) f (number (.inl (t u,i)))))
    (privateEdge (t := t) C h b ok)).congr
  intro u
  exact congrArg (fun j => pairBitsOf (Patch.pair (C u) f (finSumFinEquiv (.inl j))))
    (finProdFinEquiv.apply_symm_apply (e u))

end CubicHP.Machine.Stack.Patches
