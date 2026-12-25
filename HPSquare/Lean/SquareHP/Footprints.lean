module

public import SquareHP.VerticalGap

/-! A whole piece contributes all its columns except its own fringes.
    Double-count the surviving columns independently of orientation. -/
@[expose] public section
namespace SquareHP.Strip

namespace Section

def footprint (S : Section) (n : ℕ) (rad : ℕ → ℤ) (pos : ℕ → Site) (e : ℤ) :=
  Finset.Ico S.lo S.hi \ fringes n rad pos e

variable {S : Section} {n : ℕ} {r : ℕ → ℤ} {p : ℕ → Site} {e x : ℤ}
  (C : S.Covered n r p)
include C

theorem Covered.interior (a : x ∈ S.footprint n r p e) :
    ∃ j, j < n ∧ (p j).2 = S.y ∧ S.radius ≤ r j ∧ Deep x (p j) (r j) e := by
  obtain ⟨m,g⟩ := Finset.mem_sdiff.mp a
  obtain ⟨b,t⟩ := Finset.mem_Ico.mp m
  exact C.deep b t g

theorem Covered.length (pos : 0 ≤ e) :
    S.hi-S.lo-60*e ≤ ((S.footprint n r p e).card : ℤ) := by
  have sub : Finset.Ico S.lo S.hi ⊆ S.footprint n r p e ∪ fringes n r p e := by
    intro x m
    exact Finset.mem_union.mpr (or_iff_not_imp_right.mpr fun h => Finset.mem_sdiff.mpr ⟨m,h⟩)
  have a := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Int.card_Ico] at a
  have := fringes_card r p pos C.1
  omega

end Section

variable {ι : Type} {F : Finset ι} {S : ι → Section} {Z e : ℤ}

theorem five_levels (pos : 0 ≤ e) (small : 7*e < 2*Z)
    (inside : ∀ i ∈ F, (S i).Inside Z e) (size : ∀ i ∈ F, 17*Z ≤ 2*(S i).radius)
    (gap : ∀ i ∈ F, ∀ k ∈ F, i ≠ k → (S i).Gap (S k) e) :
    F.card ≤ 5 := by
  let b := 34*Z-2*e
  let level := fun i => 2*(S i).y-17*Z+2*e
  have h : 0 < b := by unfold b; omega
  have bound (i) (m : i ∈ F) : 0 ≤ level i ∧ level i < 5*b := by
    have a := inside i m
    have := size i m
    unfold Section.Inside at a
    unfold level b
    omega
  have count : F.card ≤ (Finset.Ico (0:ℤ) 5).card := by
    apply Finset.card_le_card_of_injOn (fun i => level i / b)
    · intro i hi
      exact Finset.mem_Ico.mpr ⟨Int.ediv_nonneg (bound i hi).1 h.le,
        (Int.ediv_lt_iff_lt_mul h).mpr (bound i hi).2⟩
    intro i hi j hj same
    by_contra ne
    have u := gap i hi j hj ne
    have c := bin_width h (a := level i) (c := level j) same
    have := size i hi
    have := size j hj
    unfold Section.Gap at u
    unfold level b at c
    omega
  rw [Int.card_Ico] at count
  exact count

end SquareHP.Strip
