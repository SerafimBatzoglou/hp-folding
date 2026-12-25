module

public import SquareFold.FlagCount
public import SquareFold.EntryRoom

/-! To use the one-row lemmas unchanged, select just this reading's
X tips. The selected subset is fixed by the old center operation.
The two rows are allowed to use different subsets. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

variable {w : Word} {A B : Finset (Idx w)} {v : ℤ}

def chosen (rev : Bool) (A : Finset (Idx w)) :=
  A.filter fun i => coord rev i ∉ pairs (X rev A)

theorem chosen_sub (rev : Bool) (A : Finset (Idx w)) : chosen rev A ⊆ A :=
  Finset.filter_subset _ _

theorem chosen_coords (rev : Bool) (A : Finset (Idx w)) :
    X rev (chosen rev A) = tips (X rev A) := by
  ext z
  rw [X,Finset.mem_image,tips,Finset.mem_sdiff,X,Finset.mem_image]
  constructor
  · rintro ⟨i,m,rfl⟩
    obtain ⟨g,h⟩ := Finset.mem_filter.mp m
    exact ⟨⟨i,g,rfl⟩,h⟩
  rintro ⟨⟨i,g,rfl⟩,h⟩
  exact ⟨i,Finset.mem_filter.mpr ⟨g,h⟩,rfl⟩

theorem chosen_units (rev : Bool) (A : Finset (Idx w)) : units (chosen rev A) = units A := by
  have e : pairs (tips (X rev A)) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun _ h => tips_skip (start h) (finish h) rfl
  rw [← X_count rev (chosen rev A),chosen_coords,count,e,Finset.card_empty,Nat.sub_zero,
    tip_count,X_count]

theorem chosen_fix (rev : Bool) (A : Finset (Idx w)) : centers (chosen rev A) = chosen rev A := by
  apply Finset.eq_of_subset_of_card_le (center_sub _)
  rw [center_card,chosen_units,← X_card rev (chosen rev A),chosen_coords,tip_count,X_count]

theorem chosen_sides (s : Sides A B) (rev : Bool) : Sides (chosen rev A) B := by
  obtain ⟨c,a,b⟩ := s
  exact ⟨c,(chosen_sub _ _).trans a,b⟩

theorem chosen_disjoint (d : Disjoint A B) (rev : Bool) : Disjoint (chosen rev A) B :=
  Disjoint.mono_left (chosen_sub _ _) d

theorem chosen_more (h : units B < units A) (rev : Bool) : units B < units (chosen rev A) := by
  rwa [chosen_units]

def reading (d : Disjoint A B) (h : units B < units A) (rev : Bool) :=
  Alignment.reading (chosen_disjoint d rev) (chosen_more h rev) rev

theorem parameters (d : Disjoint A B) (h : units B < units A) (rev : Bool) :
    (reading d h rev).a = units A ∧ (reading d h rev).b = units B ∧
    (reading d h rev).size = (B.card:ℤ) := by
  simpa only [reading,chosen_units] using
    Alignment.parameters (chosen_disjoint d rev) (chosen_more h rev) rev

theorem tip_order (d : Disjoint A B) (h : units B < units A) (rev : Bool) :
    (reading d h rev).order = ordered (tips (X rev A)) (tips (X rev B)) := by
  change inventory (chosen rev A) B rev = _
  rw [inventory,chosen_fix,chosen_coords]

def countFlags (d : Disjoint A B) (h : units B < units A) (rev : Bool) :=
  (reading d h rev).countFlags

theorem count_nonneg (d : Disjoint A B) (h : units B < units A) (rev : Bool) :
    0 ≤ countFlags d h rev := flags_nonneg _

theorem flag_tips (s : Sides A B) (d : Disjoint A B) (h : units B < units A) (rev : Bool) :
    countFlags d h rev ≤ (exposedTips (X rev A) (X rev B)).card := by
  have g := (chosen_sides s rev).spaced rev
  have k := Alignment.disjoint (chosen_disjoint d rev) rev
  rw [chosen_fix,chosen_coords] at g k
  have u := (reading d h rev).positive
  rw [tip_order] at u
  change flags (groups (single (X rev B)) (hasFlag (reading d h rev).order)
    (reading d h rev).order) ≤ _
  rw [tip_order]
  exact count_exposed k u g _

theorem obstruction (s : Sides A B) (d : Disjoint A B) (h : units B < units A)
    (p : Joint A B v) :
    let i := max (countFlags d h false) (countFlags d h true)
    i*(i-3) ≤ K A B v :=
  p.exposed d (count_nonneg d h _) (count_nonneg d h _) (flag_tips s d h _) (flag_tips s d h _)

end SquareFold.Prior
