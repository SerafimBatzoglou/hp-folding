module

public import CubicHP.StackUnionMask

/-! Concatenate variable length tables and answer indexed queries with the correct absence bit. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open BinarySource NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}

theorem records_flatten (l : List (List Tape)) :
    records l.flatten = (l.map records).flatten := by
  induction l with
  | nil => rfl
  | cons a l h => rw [List.flatten_cons,records_append,h,List.map_cons,List.flatten_cons]

theorem Table.blocks {l : ∀ u, Fin (n u) → List Tape}
    (a : Count k x n)
    (h : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, Fin (n (f w))),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => (j w).val) →
      Table (fun w => k (f w)) z (fun w => l (f w) (j w))) :
    Table k x (fun u => (List.finRange (n u)).flatMap (l u)) := by
  have size : Counts k x (fun u j => (l u j).length) := by
    apply Table.ofFn a
    intro W f z j src idx
    exact (h W f z j src idx).len
  have content : Table k x (fun u => List.ofFn fun j => records (l u j)) := by
    apply Table.ofFn a
    intro W f z j src idx
    exact (h W f z j src idx).data
  apply Table.make
  · apply size.sum.congr
    intro u
    rw [List.length_flatMap,← List.ofFn_eq_map,List.sum_ofFn]
  · apply content.joined.congr
    intro u
    simp only [List.flatMap_def,records_flatten,List.map_map,Function.comp_def,List.ofFn_eq_map]

theorem Table.indexed {l : U → List Candidate} (a : Table k x (fun u => (l u).map binary)) :
    Indexed k x l := by
  have r := Fast.refl (fun z : U × ℕ => k z.1)
    (fun z => pairBits (x z.1) (unary z.2))
  apply ((Table.trans r.first (a.pull Prod.fst)).query (j := Prod.snd) r.second).congr
  intro z
  simp only [entry,List.length_map,List.getElem?_map]
  cases (l z.1)[z.2]? <;> rfl

end CubicHP.Machine.Stack
