module

public import SquareFold.PriorTrace

/-! Uniqueness of partner markers for each row separately.
The preceding double mark supplies the inserted tip, which therefore
cannot also be present as an ordinary marker in the same shift. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {k : ℕ} {p q : Aligned}

theorem column_projection (d : Disjoint A B) (h : units B < units A) (k : ℕ) (rev : Bool) :
    List.IsRotated (reading d h rev).cells ((columnsAt d h k).map (flank rev)) := by
  have e : (reading d h false).cells.length = ((reading d h true).cells.rotate k).length := by
    rw [List.length_rotate,Reading.cell_count,Reading.cell_count,
      (parameters d h false).1,(parameters d h true).1]
  cases rev with
  | false =>
    rw [columnsAt,Reading.alignedCells,flank,ite_eq_right (by decide),List.map_fst_zip e.le]
  | true =>
    rw [columnsAt,Reading.alignedCells,flank,ite_eq_left rfl,List.map_snd_zip e.ge]
    exact ⟨k,rfl⟩

theorem aligned_predecessor (i : p ∈ columnsAt d h k) :
    ∃ z ∈ columnsAt d h k, Precedes z.1 p.1 ∧ Precedes z.2 p.2 := by
  have r (v : Bool) := closed_map ((closed_cells _).rotate (column_projection d h k v))
  have g : Alignment.Closed (fun a b => Precedes a.1 b.1 ∧ Precedes a.2 b.2) (columnsAt d h k) := by
    apply List.isChain_iff_getElem.mpr
    intro j e
    exact ⟨List.isChain_iff_getElem.mp (r false) j e,List.isChain_iff_getElem.mp (r true) j e⟩
  exact g.previous i

theorem column_unique {rev : Bool} {t : ℤ} (i : p ∈ columnsAt d h k) (j : q ∈ columnsAt d h k)
    (a : labelAt rev p = some t) (b : labelAt rev q = some t) : p = q := by
  have r := (column_projection d h k rev).map Cell.slot
  rw [Reading.slots] at r
  have u := (r.perm.filterMap Slot.partner).nodup_iff
  have n := (rows (reading d h rev).positive).2.nodup_iff.mp (inventories (disjoint (chosen_disjoint d rev) rev)).2.2.1
  have z := u.mp n
  rw [List.filterMap_map,List.filterMap_map] at z
  exact filter_unique z i j a b

variable {m : Offer} {u rev : Bool}

theorem unused_tip {p : Aligned} {y : ℤ} (i : p ∈ columnsAt d h k)
    (l : labelAt rev p = some y) (r : marker rev u p ≠ .inr y) :
    Sum.inr y ∉ (plan d h u k).map (anchor rev) := by
  intro g
  obtain ⟨m,j,t⟩ := List.mem_map.mp g
  obtain ⟨⟨x,z⟩,a,b⟩ := List.mem_filterMap.mp j
  obtain ⟨c,f⟩ := List.of_mem_zip a
  have e : marker rev u (x,z) = .inr y := (marker_emit rev c (List.mem_rotate.mp f) b).symm.trans t
  have q := column_unique i a l (marker_label e)
  exact r (q.symm ▸ e)

theorem inserted_unused {x y : ℤ} {a b : Option (Ending ℤ)}
    (i : (Cell.plain x a,Cell.plain y b) ∈ columnsAt d h k)
    (e : insertEnd u x y a b = some m) :
    Sum.inr m.tip ∉ (plan d h u k).map (anchor m.centerLeft) := by
  obtain ⟨⟨l,r⟩,g,f,t⟩ := aligned_predecessor i
  cases a <;> cases b <;> simp only [insertEnd,reduceCtorEq] at e
  obtain ⟨A1,A2⟩ := f _ _ rfl
  obtain ⟨B1,B2⟩ := t _ _ rfl
  split at e
  · rename_i c
    split at e
    · cases e
      apply unused_tip (rev := false) g A1
      simp only [marker,route,Bool.false_eq_true,↓reduceIte,A1,A2,B2,c,reduceCtorEq,ne_eq,not_false_eq_true]
    contradiction
  rename_i c
  split at e
  · cases e
    apply unused_tip (rev := true) g B1
    simp only [marker,route,↓reduceIte,B1,A2,B2,supplies_flip,c,not_false_eq_true,reduceCtorEq,ne_eq]
  contradiction

theorem plan_unused (i : m ∈ plan d h u k) (e : m.insertion) :
    Sum.inr m.tip ∉ (plan d h u k).map (anchor m.centerLeft) := by
  obtain ⟨⟨x,y⟩,g,f⟩ := List.mem_filterMap.mp i
  cases x <;> cases y
  · exact inserted_unused (d := d) (h := h) (u := u) (k := k) g f
  all_goals
    simp only [emit] at f
    try split at f
    all_goals cases f; exact Bool.noConfusion e

end SquareFold.Prior
