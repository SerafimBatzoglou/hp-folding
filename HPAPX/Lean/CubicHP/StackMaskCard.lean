module

public import CubicHP.StackCheckedFold

/-! Compute the exact cardinality from a mask and synthesize empty masks, including zero width. -/
@[expose] public section
namespace CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x : U → Tape}

open Amplify
variable {V : U → Type} [∀ u, DecidableEq (V u)] [∀ u, Fintype (V u)]
    {v : ∀ u, Numbering (V u)} {s : ∀ u, Finset (V u)}

theorem setBits_size {A : Type} [DecidableEq A] (r : Numbering A) (p : Finset A) :
    (setBits r p).length = r.n := by simp [setBits,marks]

theorem Fast.setCard (n : Count k x (fun u => (v u).n))
    (h : Fast k x (fun u => setBits (v u) (s u))) :
    Count k x (fun u => (s u).card) := by
  have a : Count k x (fun u => (Finset.univ.filter fun i => i ∈ s u).card) := by
    apply Count.filter v (fun u i => i ∈ s u) n
    intro W f z j src idx
    exact Fast.memberOf (v := fun w => v (f w)) (s := fun w => s (f w)) (e := j)
      (src.trans (h.pull f)) idx
  exact a.congr fun u => congrArg Finset.card (by ext; simp)

omit [∀ u, Fintype (V u)] in
theorem Fast.setEmpty (n : Count k x (fun u => (v u).n)) :
    Fast k x (fun u => setBits (v u) ∅) := by
  apply Fast.tabulateSet n
  intro W f z j src idx
  exact (Fast.const _ _ [false]).congr fun _ => by simp

end CubicHP.Machine.Stack
