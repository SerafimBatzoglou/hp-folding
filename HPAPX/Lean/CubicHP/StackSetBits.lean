module

public import CubicHP.StackGraphTable

/-! Read or produce the exact membership vector of any numbered finite set. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open Amplify
variable {U R : Type} {k : U → R} {x : U → Tape}
    {V : U → Type} [∀ u, DecidableEq (V u)]
    {v : ∀ u, Numbering (V u)} {s : ∀ u, Finset (V u)}

def setBits {A : Type} (r : Numbering A) (a : Finset A) := marks (a.image r.idx)

theorem Fast.memberOf (h : Fast k x (fun u => setBits (v u) (s u)))
    {e : ∀ u, V u} (a : Count k x (Games.atIndex v e)) :
    Fast k x (fun u => [decide (e u ∈ s u)]) := by
  apply (h.marked (s := fun u => (s u).image (v u).idx) (i := fun u => (v u).idx (e u)) a).congr
  intro u
  simp

theorem Fast.tabulateSet (n : Count k x (fun u => (v u).n))
    (h : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, V (f w)),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (Games.atIndex (fun w => v (f w)) j) →
      Fast (fun w => k (f w)) z (fun w => [decide (j w ∈ s (f w))])) :
    Fast k x (fun u => setBits (v u) (s u)) := by
  apply Fast.marking (s := fun u => (s u).image (v u).idx) n
  intro W f z j src idx
  have q := h W f z (fun w => (v (f w)).idx.symm (j w)) src
    (idx.congr fun w => by simp [Games.atIndex])
  exact q.congr fun w => by simp [Finset.mem_image,← Equiv.eq_symm_apply]

end CubicHP.Machine.Stack
