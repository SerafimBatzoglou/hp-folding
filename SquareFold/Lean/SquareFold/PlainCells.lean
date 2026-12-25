module

public import SquareFold.PlainColor

/-! Trace a plain cell and its possible end token back to the
physical reading. The preceding piece can cross the row seam. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {x y : ℤ}
  {d : Disjoint A B} {h : units B < units A}

theorem plain_source {R : Reading ℤ ℤ} {a : Option (Ending ℤ)}
    (i : Cell.plain x a ∈ R.cells) :
    x ∈ (pieces R.order).map Piece.plain ∧ ∃ q ∈ pieces R.order, R.ending q = a := by
  obtain ⟨⟨p,q⟩,s,t⟩ := List.mem_flatMap.mp i
  obtain ⟨l,r⟩ := List.of_mem_zip s
  have u : q ∈ pieces R.order := List.mem_rotate.mp r
  rcases List.mem_cons.mp t with e|e
  · obtain ⟨rfl,rfl⟩ := Cell.plain.inj e
    exact ⟨List.mem_map_of_mem l,_,u,rfl⟩
  obtain ⟨z,k,g⟩ := List.mem_map.mp e
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp k
  contradiction

theorem cell_center {c : Cell ℤ ℤ} (i : c ∈ (reading d h rev).cells) :
    c.slot.center ∈ X rev (centers A) := by
  have p := (reading d h rev).positive
  have s := List.mem_map_of_mem (f := Cell.slot) i
  rw [Reading.slots] at s
  rw [← (inventories (disjoint d rev)).2.1,List.mem_toFinset]
  exact (rows p).1.mem_iff.mpr (List.mem_map_of_mem s)

theorem cell_tip {z : ℤ} {k : ℕ} (i : Cell.marked z y k ∈ (reading d h rev).cells) :
    y ∈ tips (X rev B) := by
  have p := (reading d h rev).positive
  have s := List.mem_map_of_mem (f := Cell.slot) i
  rw [Reading.slots] at s
  rw [← (inventories (disjoint d rev)).2.2.2,List.mem_toFinset]
  exact (rows p).2.mem_iff.mpr (List.mem_filterMap.mpr ⟨_,s,rfl⟩)

theorem plain_empty (a : Sides A B) {q : Option (Ending ℤ)}
    (i : Cell.plain x q ∈ (reading d h rev).cells) : x+1 ∉ X rev B :=
  plain_gap (disjoint d rev) (reading d h rev).positive (a.spaced rev) (plain_source i).1

theorem prior_mem {L : List (ℤ ⊕ ℤ)} {p : Piece ℤ ℤ} (r : 0 < net L)
    (m : p ∈ pieces L) (i : y ∈ ys p.run) : y ∈ ys L := by
  apply (ys_cycle r).mem_iff.mpr
  obtain ⟨a,j,k⟩ := List.mem_filterMap.mp i
  exact List.mem_filterMap.mpr ⟨a,List.mem_flatMap.mpr
    ⟨p,m,List.mem_cons_of_mem _ j⟩,k⟩

theorem prior_flag {q : Ending ℤ} (i : Cell.plain x (some q) ∈ (reading d h rev).cells)
    (f : q.run.flag) :
    q.tip ∈ tips (X rev B) ∧ q.tip+1 ∈ X rev (centers A) := by
  have pos := (reading d h rev).positive
  obtain ⟨p,j,e⟩ := (plain_source i).2
  unfold Reading.ending at e
  split at e
  · cases e
    refine ⟨?_,plain_center (disjoint d rev) pos ?_⟩
    · rw [← (inventories (disjoint d rev)).2.2.2,List.mem_toFinset]
      exact prior_mem pos j (List.getLast_mem _)
    simp only [reading,hasFlag] at f
    rw [List.getLast?_eq_some_getLast (by
      have := ‹0 < (sizes _ p).length›
      simp only [sizes,List.length_map,List.length_zip] at this
      exact List.length_pos_iff.mp (by omega))] at f
    exact of_decide_eq_true f
  contradiction

end SquareFold.Alignment
