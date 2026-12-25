module

public import SquareFold.MarkerFlag

/-! The marker of an emitted match is its center, its partner
tip, or the skipped plain center one step past an insertion. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

def anchor (rev : Bool) (m : Offer) : Token :=
  if rev = m.centerLeft then
    if m.insertion then .inl (m.tip+1) else .inr m.tip
  else .inl m.center

theorem marked_pos {R : Reading ℤ ℤ} {x y : ℤ} {j : ℕ}
    (h : Cell.marked x y j ∈ R.cells) : 0 < j := by
  have m := List.mem_map_of_mem (f := Cell.slot) h
  rw [Reading.slots,row] at m
  obtain ⟨p,_,e⟩ := List.mem_flatMap.mp m
  rcases List.mem_cons.mp e with a|a
  · simp [Cell.slot] at a
  obtain ⟨i,b,g⟩ := List.mem_iff_getElem.mp a
  have z := (mark_at b).1
  rw [g] at z
  change j=i+1 at z
  omega

theorem supplies_flip (u : Bool) (i j : ℕ) : supplies (!u) j i ↔ ¬ supplies u i j := by
  have := win_flip u i j
  have := win_cases u i j
  rw [← win_iff,← win_iff]
  omega

theorem no_supply {u : Bool} {i : ℕ} (h : 0 < i) : ¬ supplies u i 0 := by
  unfold supplies
  omega

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {m : Offer} {u : Bool}

theorem marker_insert (rev : Bool) {x y : ℤ} {a b : Option (Ending ℤ)}
    (l : Cell.plain x a ∈ (reading d h false).cells)
    (r : Cell.plain y b ∈ (reading d h true).cells)
    (e : insertEnd u x y a b = some m) :
    anchor rev m = marker rev u (.plain x a,.plain y b) := by
  cases a <;> cases b <;> simp only [insertEnd,reduceCtorEq] at e
  split at e
  · split at e
    · cases e
      have g := prior_neighbor l (by assumption)
      subst x
      cases rev <;> rfl
    contradiction
  split at e
  · cases e
    have g := prior_neighbor r (by assumption)
    subst y
    cases rev <;> rfl
  contradiction

theorem marker_emit (rev : Bool) {x y : Cell ℤ ℤ}
    (l : x ∈ (reading d h false).cells) (r : y ∈ (reading d h true).cells)
    (e : emit (reading d h false).single (reading d h true).single u x y = some m) :
    anchor rev m = marker rev u (x,y) := by
  cases x with
  | plain x a =>
    cases y with
    | plain y b => exact marker_insert rev l r e
    | marked y t i =>
      rw [emit] at e
      cases e
      cases rev
      · rfl
      simp [anchor,marker,route,Cell.slot,no_supply (marked_pos r)]
  | marked x t i =>
    cases y with
    | plain y b =>
      rw [emit] at e
      cases e
      cases rev
      · simp [anchor,marker,route,Cell.slot,no_supply (marked_pos l)]
      rfl
    | marked y v j =>
      rw [emit] at e
      split at e <;> cases e <;> cases rev <;>
        simp_all only [anchor,marker,route,Cell.slot,Bool.false_eq_true,Bool.true_eq_false,
          supplies_flip,↓reduceIte,not_true_eq_false,not_false_eq_true]

end SquareFold.Alignment
