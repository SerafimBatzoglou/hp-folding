module
public import TriAPX.CopyReading

/-! Flatten a variable number of variable-size lists in their original
order, with a machine supplying each entry by its two indices. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.BinarySource

variable {U R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}
  {m : ∀ u, Fin (n u) → ℕ}

theorem candidatesOfTable {l : U → List Candidate}
    (h : Table k x (fun u => (l u).map binary)) : Candidates k x l where
  count := h.len.congr (fun _ => List.length_map _)
  fetch := by
    intro V g z j a c
    apply ((Table.trans a (h.pull g)).read c).congr
    intro v
    rw [List.getElem?_map]
    cases (l (g v))[j v]? <;> rfl

theorem nested (a : Count k x n) (b : Counts k x m)
    (y : ∀ u i, Fin (m u i) → Candidate)
    (h : ∀ (W : Type) (f : W → U) (z : W → Tape)
      (i : ∀ w, Fin (n (f w))) (j : ∀ w, Fin (m (f w) (i w))),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => (i w).val) →
      Count (fun w => k (f w)) z (fun w => (j w).val) →
      Fast (fun w => k (f w)) z (fun w => binary (y (f w) (i w) (j w)))) :
    Candidates k x (fun u => (List.ofFn (fun i => List.ofFn (y u i))).flatten) := by
  apply candidatesOfTable
  simp only [List.map_flatten,List.map_ofFn,Function.comp_def]
  apply Table.flatten
  simp only [List.map_ofFn,Function.comp_def]
  apply Table.ofFn a
  intro W f z i src idx
  apply Table.ofFn (b W f z i src idx)
  intro V g s j t v
  exact h V (f ∘ g) s (fun w => i (g w)) j (t.trans (src.pull g))
    (Pins.count_from idx t) v

end TriAPX.Program
