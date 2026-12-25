module

public import SquareFold.AlignCell

/-! The ordinary slots project in the original order. The preceding
runs project in a circular permutation, with one occurrence for each
nonempty run. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β γ : Type}

theorem flat_options (f : α → Option β) (L : List α) :
    L.flatMap (fun a => (f a).toList) = L.filterMap f := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons,ih,List.filterMap_cons]
    cases f a <;> rfl

def prevs (L : List γ) := L.rotate (L.length-1)

theorem prevs_length (L : List γ) : (prevs L).length = L.length := List.length_rotate _ _

namespace Reading

variable (A : Reading α β)

def cells : List (Cell α β) :=
  let L := pieces A.order
  (L.zip (prevs L)).flatMap fun z => A.part z.1 z.2

theorem slots : A.cells.map Cell.slot = row A.order := by
  simp only [cells,List.map_flatMap,part_slot]
  rw [← List.flatMap_map Prod.fst columns,List.map_fst_zip (prevs_length _).ge]
  rfl

theorem cell_count : A.cells.length = A.a := by
  rw [← List.length_map (f := Cell.slot),slots]
  exact (totals A.positive).1

theorem ends :
    A.cells.filterMap Cell.prior = (prevs (pieces A.order)).filterMap (gather A.single A.flagged) := by
  simp only [cells,List.filterMap_flatMap,part_prior]
  rw [← List.flatMap_map Prod.snd (fun p => (gather A.single A.flagged p).toList),
      List.map_snd_zip (prevs_length _).le,flat_options]

theorem run_perm : (A.cells.filterMap Cell.prior).Perm A.runs := by
  rw [ends]
  exact (List.rotate_perm _ _).filterMap _

def tag (x : Cell α β) := stamp A.single x.slot

theorem tag_list : A.cells.filterMap A.tag = A.runs.flatMap tags := by
  change A.cells.filterMap (stamp A.single ∘ Cell.slot) = _
  rw [← List.filterMap_map,slots]
  exact grouped A.single A.flagged A.order

end Reading
end SquareFold.Alignment
