module

public import CubicHP.StackMatchingRows

/-! Read and tabulate finite sets by membership bits and quantify over any numbered finite type. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open Amplify
variable {U R : Type} {k : U → R} {x : U → Tape}
    {V : U → Type} [∀ u, Fintype (V u)]

theorem Fast.someIndex (v : ∀ u, Numbering (V u)) (p : ∀ u, V u → Prop)
    [∀ u, DecidablePred (p u)] (a : Count k x (fun u => (v u).n))
    (h : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, V (f w)),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (Games.atIndex (fun w => v (f w)) j) →
      Fast (fun w => k (f w)) z (fun w => [decide (p (f w) (j w))])) :
    Fast k x (fun u => [decide (∃ j, p u j)]) := by
  apply (Count.filter v p a h).pos.congr
  intro u
  simp [Finset.card_pos,Finset.Nonempty]

variable {n : U → ℕ} {s : ∀ u, Finset (Fin (n u))}
open Clause

def flags {m : ℕ} (t : Finset (Fin m)) (i : Fin m) : Bit := if i ∈ t then 1 else 0
def marks {m : ℕ} (t : Finset (Fin m)) := binary (List.ofFn (flags t))

theorem Fast.marked (a : Fast k x (fun u => marks (s u)))
    {i : ∀ u, Fin (n u)} (b : Count k x (fun u => (i u).val)) :
    Fast k x (fun u => [decide (i u ∈ s u)]) := by
  apply ((Games.bit_at (y := fun u => flags (s u)) (j := i) a b).truth
    (fun p => decide (p = 1))).congr
  intro u
  by_cases e : i u ∈ s u <;> simp [flags,e]

theorem Fast.marking (a : Count k x n)
    (h : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, Fin (n (f w))),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => (j w).val) →
      Fast (fun w => k (f w)) z (fun w => [decide (j w ∈ s (f w))])) :
    Fast k x (fun u => marks (s u)) := by
  apply Fast.assignment (y := fun u => flags (s u)) a
  intro W f z j src idx
  have t := (Selects.bit (h W f z j src idx)).map fun b => if b then (1 : Bit) else 0
  simpa only [flags,decide_eq_true_eq] using t

end CubicHP.Machine.Stack
