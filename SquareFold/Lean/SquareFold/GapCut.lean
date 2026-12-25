module

public import SquareFold.Opening

/-! With all X representatives in one circular gap of the Y
representatives, a cut can use every representative on one arm.
The same holds with the roles interchanged. -/
@[expose] public section
namespace SquareFold.Cuts
open SquareFold.Units

variable {A B : Finset ℤ} {c u x y : ℤ}

theorem rank_order (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B) :
    rank A B x < rank A B y ↔ x < y := by
  refine ⟨fun h => ?_,rank_lt hx⟩
  by_contra! bad
  rcases bad.eq_or_lt with rfl|l
  · exact h.false
  exact h.not_ge (rank_lt hy l).le

theorem earlier
    (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B) :
    pos A B c x < pos A B c y ↔
      (x < y ∧ (rank A B y < c ∨ c ≤ rank A B x)) ∨
      (y < x ∧ rank A B y < c ∧ c ≤ rank A B x) := by
  rw [← rank_order hx hy,← rank_order hy hx]
  have := rank_bounds hx
  have := rank_bounds hy
  unfold pos
  omega

theorem gap_order {R : Finset ℤ} (hu : u ∈ R) (hy : y ∈ R)
    (o : predecessor R x = u) (a : x ≠ y) (b : x ≠ u) :
    (u < x ∧ (y ≤ u ∨ x < y)) ∨ (x < u ∧ x < y ∧ y ≤ u) := by
  unfold predecessor at o
  split at o
  · rename_i ne
    have := (Finset.mem_filter.mp (Finset.max'_mem _ ne)).2
    by_cases k : y < x
    · have := Finset.le_max' (R.filter (· < x)) y (Finset.mem_filter.mpr ⟨hy,k⟩)
      omega
    omega
  rename_i empty
  have no : ¬ y < x := fun lt => empty ⟨y,Finset.mem_filter.mpr ⟨hy,lt⟩⟩
  have nu : ¬ u < x := fun lt => empty ⟨u,Finset.mem_filter.mpr ⟨hu,lt⟩⟩
  have ne : R.Nonempty := ⟨u,hu⟩
  rw [dite_eq_left ne] at o
  have := Finset.le_max' _ y hy
  omega

/-- Rotate the B-before-A order to start at the first A. -/
theorem rotate_gap (ne : A.Nonempty)
    (ord : ∀ x ∈ A, ∀ y ∈ B, pos A B c y < pos A B c x) :
    ∃ k ∈ cuts A B, ∀ x ∈ A, ∀ y ∈ B, pos A B k x < pos A B k y := by
  obtain ⟨s,hs,mn⟩ := Finset.exists_min_image A (pos A B c) ne
  have sm : s ∈ A ∪ B := Finset.mem_union_left B hs
  refine ⟨_,Finset.mem_Ico.mpr (rank_bounds sm),?_⟩
  intro x hx y hy
  have a := mn x hx
  have b := ord s hs y hy
  have := rank_bounds sm
  have := rank_bounds (Finset.mem_union_left B hx)
  have := rank_bounds (Finset.mem_union_right A hy)
  unfold pos at *
  omega

def Split (A B : Finset ℤ) : Prop :=
  ∃ k ∈ cuts A B, (∀ x ∈ A, pos A B k x < B.card) ∨
    (∀ y ∈ B, (B.card:ℤ) ≤ pos A B k y)

theorem split_of_order (ne : A.Nonempty)
    (ord : ∀ x ∈ A, ∀ y ∈ B, pos A B c y < pos A B c x) : Split A B := by
  obtain ⟨k,h,p⟩ := rotate_gap ne ord
  refine ⟨k,h,?_⟩
  by_cases q : ∀ x ∈ A, pos A B k x < B.card
  · exact Or.inl q
  push Not at q
  obtain ⟨x,hx,a⟩ := q
  exact Or.inr fun y hy => a.trans (p x hx y hy).le

theorem split_right (ne : A.Nonempty) (dis : Disjoint A B) (hu : u ∈ A)
    (o : ∀ y ∈ B, predecessor A y = u) : Split A B := by
  let c := rank A B u + 1
  apply split_of_order (c := c) ne
  intro x hx y hy
  have a := Finset.mem_union_left B hx
  have b := Finset.mem_union_right A hy
  have t := Finset.mem_union_left B hu
  rw [earlier b a]
  have r := gap_order hu hx (o y hy) (fun e => Finset.disjoint_left.mp dis hx (e ▸ hy))
    (fun e => Finset.disjoint_left.mp dis hu (e ▸ hy))
  have := rank_order t a
  have := rank_order t b
  unfold c
  omega

theorem split_left {T : Finset ℤ} (ne : A.Nonempty) (dis : Disjoint A (reflect (-1) T))
    (hu : u ∈ T) (o : ∀ x ∈ A, predecessor T (-1-x) = u) : Split A (reflect (-1) T) := by
  let B := reflect (-1) T
  have h : -1-u ∈ B := reflected.mpr (by simpa using hu)
  have t := Finset.mem_union_right A h
  apply split_of_order (c := rank A B (-1-u)) ne
  intro x hx y hy
  have a := Finset.mem_union_left B hx
  have b := Finset.mem_union_right A (show y ∈ B from hy)
  rw [earlier b a]
  have r := gap_order hu (reflected.mp hy) (o x hx)
    (fun e => Finset.disjoint_left.mp dis hx ((show y=x by omega) ▸ hy))
    (fun e => Finset.disjoint_left.mp dis hx (reflected.mpr (e.symm ▸ hu)))
  have := rank_order a t
  have := rank_order b t
  omega

end SquareFold.Cuts
