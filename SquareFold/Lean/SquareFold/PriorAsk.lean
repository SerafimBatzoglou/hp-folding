module

public import SquareFold.PriorLookup

/-! Exact accounting of the local gains on every shift. No gain
is taken on a run-end insertion in a doubly plain column. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

theorem win_mem {R : ReadingZ} {t : Window} (i : t ∈ windows R) : t.1 ∈ R.cells := by
  rw [← now R]
  exact List.mem_map_of_mem i

theorem rank_pos {R : ReadingZ} {z y : ℤ} {r : ℕ}
    (h : Cell.marked z y r ∈ R.cells) : 0 < r := by
  have m : (R.single y,r) ∈ R.cells.filterMap R.tag := List.mem_filterMap.mpr ⟨_,h,rfl⟩
  rw [R.tag_list] at m
  obtain ⟨a,_,k⟩ := List.mem_flatMap.mp m
  exact (List.mem_zipIdx k).1

theorem no_insert (S T : Finset ℤ) (R U : ReadingZ) (u : Bool) (x y : ℤ)
    (p q : Option (Ending ℤ)) :
    zeroOpt (lookupRule S T R U) (insertEnd u x y p q) = 0 := by
  cases p with
  | none => rfl
  | some p =>
    cases q with
    | none => rfl
    | some q =>
      rw [insertEnd]
      split_ifs <;> rfl

theorem plain_prize (S T : Finset ℤ) (U : ReadingZ) (x y : ℤ) (p q : Option (Ending ℤ))
    (a b : CellZ) : prize S T U (.plain x p,a) (.plain y q,b) = 0 := by
  have e : twoY U (.plain y q) = 0 := rfl
  simp [prize,e,Cell.slot]

theorem asked (S T : Finset ℤ) (R U : ReadingZ) (a : Unique R) (b : Unique U)
    (u : Bool) (x y : Window) (i : x ∈ windows R) (j : y ∈ windows U) :
    ask S T R U u x y =
      zeroOpt (lookupRule S T R U) (emit R.single U.single u x.1 y.1) := by
  rcases x with ⟨x,c⟩
  rcases y with ⟨y,t⟩
  cases x with
  | plain x p =>
    cases y with
    | plain y q =>
      rw [ask,emit,no_insert]
      split <;> exact plain_prize _ _ _ _ _ _ _ _ _
    | marked y z j' =>
      have e : supplies u 0 j' := Or.inl (rank_pos (win_mem j))
      simp only [ask,Cell.slot,e,↓reduceIte]
      exact (award_eq (S := S) (T := T) (z := z) a b i j rfl).symm
  | marked x z i' =>
    cases y with
    | plain y q =>
      have e := rank_pos (win_mem i)
      have f : ¬ supplies u i' 0 := by unfold supplies; omega
      simp only [ask,Cell.slot,f,↓reduceIte]
      exact (award_eq (S := T) (T := S) (z := z) b a j i rfl).symm
    | marked y v j' =>
      rw [ask,emit]
      change (if supplies u i' j' then _ else _) = _
      split
      · exact (award_eq (S := S) (T := T) (z := v) a b i j rfl).symm
      exact (award_eq (S := T) (T := S) (z := z) b a j i rfl).symm

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)

theorem ask_total (u : Bool) :
    cross (windows (reading d h false)) (windows (reading d h true))
      (ask (X false A) (X true A) (reading d h false) (reading d h true) u) =
      total d h u (rule d h) := by
  rw [total_eq]
  conv => rhs; rw [← now (reading d h false),← now (reading d h true),← cross_map]
  apply le_antisymm
  · exact tally_mono fun x i => tally_mono fun y j =>
      (asked _ _ _ _ (unique_reading d h _) (unique_reading d h _) u x y i j).le
  exact tally_mono fun x i => tally_mono fun y j =>
    (asked _ _ _ _ (unique_reading d h _) (unique_reading d h _) u x y i j).ge

end SquareFold.Prior
