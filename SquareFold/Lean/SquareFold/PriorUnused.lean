module

public import SquareFold.PriorUnique

/-! A flagged run supplying an insertion supplied the center
in the preceding column. Its last partner therefore has no tip
marker anywhere else in that row at this alignment. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units
variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {k : ℕ} {m : Offer} {u rev : Bool}

theorem marker_label {p : Aligned} {y : ℤ} (e : marker rev u p = .inr y) :
    labelAt rev p = some y := by
  cases rev <;> simp only [marker,route,labelAt,flank,↓reduceIte,Bool.false_eq_true] at e ⊢
  all_goals split at e <;> try contradiction
  all_goals split at e <;> simp_all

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
  · exact inserted_unused g f
  all_goals
    simp only [emit] at f
    try split at f
    all_goals cases f; contradiction

end SquareFold.Alignment
