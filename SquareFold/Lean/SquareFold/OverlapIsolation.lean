module

public import SquareFold.OverlapSites
public import SquareFold.Products

/-! Combine the matrix estimate with the true number of isolated
sites on each side, counting either orientation of the backbone. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP

theorem recovered (s t : Finset ℤ) (v : ℕ)
    (n : s.card ≤ v+(marks s t ∪ otherMarks s t).card) :
    (s.card:ℤ) + (both t s).card + (short t s).card + (alone t s).card ≤
      v + ((marks s t).card:ℤ) + (otherMarks s t).card := by
  have := twice_marked s t
  have := Finset.card_union_add_card_inter (marks s t) (otherMarks s t)
  omega

variable {w : Word}

theorem signed_bond (rev : Bool) {i j : Idx w} (e : Along i j) :
    coord rev i + (-1-coord rev j) = 0 ∨ coord rev i + (-1-coord rev j) = -2 := by
  cases rev <;> simp only [coord,Along,Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem incident {s t : Finset ℤ} {x y : ℤ} (i : x ∈ s) (j : y ∈ t)
    (h : x+y=0 ∨ x+y= -2) : x ∈ marks s t ∪ otherMarks s t := by
  rcases h with e|e
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨i,by rwa [show -x=y by omega]⟩)
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨i,by rwa [show -x-2=y by omega]⟩)

theorem left_union (rev : Bool) (s t : Finset (Idx w)) :
    (X rev s).card ≤ (isolated s t).card +
      (marks (X rev s) (Y rev t) ∪ otherMarks (X rev s) (Y rev t)).card := by
  rw [← X_card rev (isolated s t)]
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro x i
  obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp i
  by_cases h : ∃ b ∈ t, Along a b
  · obtain ⟨b,n,e⟩ := h
    exact Finset.mem_union_right _ (incident (Finset.mem_image_of_mem _ m)
      (reflected.mpr (by rw [show -1-(-1-coord rev b)=coord rev b by omega]
                         exact Finset.mem_image_of_mem _ n)) (signed_bond rev e))
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨m,h⟩))

theorem right_union (rev : Bool) (s t : Finset (Idx w)) :
    (Y rev t).card ≤ (isolated t s).card +
      (marks (Y rev t) (X rev s) ∪ otherMarks (Y rev t) (X rev s)).card := by
  rw [← Y_card rev (isolated t s)]
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro x i
  obtain ⟨b,n,e⟩ := Finset.mem_image.mp (reflected.mp i)
  by_cases h : ∃ a ∈ s, Along b a
  · obtain ⟨a,m,l⟩ := h
    have z := signed_bond rev l.symm
    exact Finset.mem_union_right _ (incident i (Finset.mem_image_of_mem _ m) (by omega))
  exact Finset.mem_union_left _ (reflected.mpr
    (Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨n,h⟩,e⟩))

theorem isolated_credit (rev : Bool) (s t : Finset (Idx w)) :
    let q := ((marks (X rev s) (Y rev t)).card:ℤ)
    q^2 ≤ 2*cost s t rev + 6*((edges s t).card + ((isolated s t).card:ℤ) - s.card) + 9 ∧
    q^2 ≤ 2*cost s t rev + 6*((edges s t).card + ((isolated t s).card:ℤ) - t.card) + 9 := by
  have a := recovered _ _ _ (left_union rev s t)
  have b := recovered _ _ _ (right_union rev s t)
  rw [X_card] at a
  rw [Y_card,marks_symm (Y rev t),other_symm (Y rev t)] at b
  have h := all_marks rev s t
  have l := (matrix (X rev s) (Y rev t)).overlapY
  have r := (matrix (X rev s) (Y rev t)).overlapX
  simp only [cost,matrix] at l r ⊢
  omega

end SquareFold.Units
