module

public import CubicHP.StackMatchingFamily

/-! Private and shared identifiers in the edge and vertex numberings of the glued graph. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Patches

open Amplify Patch
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Triples.Data}
    {t : ∀ u, Fin (d u).count} {v : ∀ u, Fin (d u).side}

theorem length (h : Triples.Emits k x d) (r : ℕ) :
    Count k x (fun u => count (d u).count (d u).side r) :=
  (h.count.mul (.const _ _ r)).add ((Count.const _ _ 3).mul (h.side.mul (.const _ _ 2)))

theorem shared (h : Triples.Emits k x d) (r : ℕ) (a : Fin 3)
    (i : Count k x (fun u => (v u).val)) (b : Fin 2) :
    Count k x (fun u => (number (p := (d u).count) (d := r) (.inr (a,v u,b))).val) :=
  (h.count.mul (.const _ _ r)).add (((Count.const _ _ b.val).add ((Count.const _ _ 2).mul i)).add
    ((h.side.mul (.const _ _ 2)).mul (.const _ _ a.val)))

theorem put (h : Triples.Emits k x d) (a : Count k x (fun u => (t u).val))
    (r : ℕ) (i : Fin (r+6)) :
    Count k x (fun u => (number (place (d u).atRow r (t u) i)).val) := by
  rcases cases_pos i with ⟨q,rfl⟩|⟨q,rfl⟩
  · simp only [place_in]
    exact (Count.const _ _ q.val).add ((Count.const _ _ r).mul a)
  · simp only [place_out]
    exact shared (v := fun u => (d u).atRow (t u) (part q)) h r (part q)
      (h.get (i := t) a (part q)) (bit q)

theorem edge_at (h : Triples.Emits k x d) (a : Count k x (fun u => (t u).val)) (i : Fin 33) :
    Count k x (fun u => (edge (d u).atRow (t u) i).val) :=
  put (t := t) h a 27 i

theorem corner_at (h : Triples.Emits k x d) (a : Count k x (fun u => (t u).val)) (i : Fin 12) :
    Count k x (fun u => corner (d u).atRow (t u) i) :=
  put (t := t) h a 6 i

end CubicHP.Machine.Stack.Patches
