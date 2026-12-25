module

public import FccHP.Touched

/-! Only H sites outside the covered visits cost anything.
It suffices to exhibit enough neighbors and touched sites. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} (f : Fold w)

variable {α : Type} (I : Finset α) (blackPart markedPart : α → Finset Site)

theorem interior_loss
    (sub : ∀ i ∈ I, blackPart i ⊆ f.black)
    (dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (blackPart i) (blackPart j))
    (mark : ∀ i ∈ I, markedPart i ⊆ f.touched)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (markedPart i) (markedPart j))
    (cover : ∀ i ∈ I, 24*(blackPart i).card ≤ 2*(∑ x ∈ blackPart i, f.degree x) +
      3*(markedPart i).card) :
    f.deficit + 24*(∑ i ∈ I, (blackPart i).card) ≤ 24*(hs w).card := by
  have black : I.biUnion blackPart ⊆ f.black :=
    Finset.biUnion_subset.mpr sub
  have marks : I.biUnion markedPart ⊆ f.touched :=
    Finset.biUnion_subset.mpr mark
  have bd := Finset.sum_le_sum_of_subset_of_nonneg (f := f.degree) black (by intros; omega)
  have md := Finset.card_le_card marks
  rw [Finset.sum_biUnion dis] at bd
  rw [Finset.card_biUnion sep] at md
  have lo := Finset.sum_le_sum cover
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at lo
  have total := f.degree_budget
  omega

end FccHP.Fold
