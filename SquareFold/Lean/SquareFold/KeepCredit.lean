module

public import SquareFold.SingleOverlap

/-! Combine the two ways of counting first credits. Every second
credit lost is bounded separately. This is the full lower estimate
from the inner-turn argument, with the actual long-entry counts. -/
@[expose] public section
namespace SquareFold.Middle.Matrix

variable {q : ℤ} (p : Matrix q)

def F₁ := (q-p.f-p.i)*(q-p.g-p.j)
def R₁ := p.i*(p.g+p.B)+p.j*(p.f+p.A)+p.i*p.j

theorem combine : p.main = p.F₁ + p.R₁ - ((q-p.f)+(q-p.g)) := by
  unfold main F₁ R₁
  linarith only [congrArg (fun z => p.j * z) p.sizeX,congrArg (fun z => p.i * z) p.sizeY]

end SquareFold.Middle.Matrix

namespace SquareFold.Units.Bonus
open Middle
variable (s t : Finset ℤ) (O : Finset (ℤ × ℤ))

def narrow := atGap s t 0 ∪ atGap s t 2
def keptFront := front s t \ (O ∩ narrow s t)
def keptRest := (rest s t \ O) ∪ compulsory s t
def firstCredit := keptFront s t O ∪ keptRest s t O
def secondCredit := twicePaid s t \ narrow s t

theorem front_card : ((front s t).card:ℤ) = (matrix s t).F₁ := by
  have count (a b : Finset ℤ) : ((firsts a b).card:ℤ) =
      (marks a b).card - ((both a b).card:ℤ) - (alone a b).card := by
    rw [first_count]
    have := total a b
    omega
  rw [front,Finset.card_product,Nat.cast_mul,count,count,marks_symm t s]
  rfl

theorem keptRest_sub : keptRest s t O ⊆ rest s t :=
  Finset.union_subset Finset.sdiff_subset (compulsory_sub _ _)

theorem first_sub : firstCredit s t O ⊆ hits s t ×ˢ hits t s :=
  (Finset.union_subset_union Finset.sdiff_subset (keptRest_sub _ _ _)).trans (eligible _ _)

theorem first_card : (firstCredit s t O).card =
    (keptFront s t O).card + (keptRest s t O).card :=
  Finset.card_union_of_disjoint ((front_rest _ _).mono Finset.sdiff_subset (keptRest_sub _ _ _))

theorem loss (U V : Finset (ℤ × ℤ)) :
    (U.card:ℤ) - V.card ≤ ((U \ V).card:ℤ) := by
  have := Finset.card_sdiff_add_card U V
  have := Finset.card_le_card (show U ⊆ U ∪ V from Finset.subset_union_left)
  omega

theorem second_bound :
    let p := matrix s t
    max 0 (p.f*p.g+p.second-p.firstFirst-min p.stops (min (p.f-p.n) (p.g-p.m))) ≤
      ((secondCredit s t).card:ℤ) := by
  have e := Finset.card_sdiff_add_card_inter (twicePaid s t) (narrow s t)
  rw [narrow,Finset.inter_union_distrib_left] at e
  have := Finset.card_union_le (twicePaid s t ∩ atGap s t 0) (twicePaid s t ∩ atGap s t 2)
  have a := Finset.card_le_card (show twicePaid s t ∩ atGap s t 0 ⊆ atGap s t 0
      from Finset.inter_subset_right)
  rw [gap_card] at a
  have := near_one s t
  have := short_second s t
  have := twice_card s t
  unfold secondCredit narrow
  dsimp only
  omega

theorem front_bound :
    (matrix s t).F₁ - (matrix s t).firstFirst - (matrix s t).stops ≤
      ((keptFront s t O).card:ℤ) := by
  have := loss (front s t) (O ∩ narrow s t)
  have := Finset.card_le_card (show O ∩ narrow s t ⊆ narrow s t from Finset.inter_subset_right)
  have a := Finset.card_union_le (atGap s t 0) (atGap s t 2)
  rw [gap_card,gap_card] at a
  have := near_one s t
  have := near_three s t
  have := front_card s t
  unfold keptFront narrow at *
  omega

theorem first_bound
    (lim : (O.card:ℤ) ≤ (((marks s t).card:ℤ)-(matrix s t).f) +
        (((marks s t).card:ℤ)-(matrix s t).g)) :
    max (matrix s t).main (matrix s t).alternative ≤ ((firstCredit s t O).card:ℤ) := by
  have r : ((rest s t).card:ℤ) = (matrix s t).R₁ := rest_card s t
  apply max_le
  · have sub : (front s t ∪ rest s t) \ O ⊆ firstCredit s t O := by
      rw [Finset.union_sdiff_distrib]
      exact Finset.union_subset_union
        (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.inter_subset_left)
        Finset.subset_union_left
    have := Finset.card_le_card sub
    have a := loss (front s t ∪ rest s t) O
    rw [Finset.card_union_of_disjoint (front_rest _ _),Nat.cast_add,front_card,r] at a
    rw [Matrix.combine]
    omega
  have a := front_bound s t O
  have b := compulsory_bound s t
  have := Finset.card_le_card (show compulsory s t ⊆ keptRest s t O from Finset.subset_union_right)
  have := Finset.card_le_card (show rest s t \ O ⊆ keptRest s t O from Finset.subset_union_left)
  have := loss (rest s t) O
  unfold Matrix.F₁ at a
  unfold Matrix.R₁ at r
  rw [first_card]
  unfold Matrix.alternative
  dsimp only
  omega

theorem total_bound
    (lim : (O.card:ℤ) ≤ (((marks s t).card:ℤ)-(matrix s t).f) +
        (((marks s t).card:ℤ)-(matrix s t).g)) :
    (matrix s t).credit ≤
      ((firstCredit s t O).card:ℤ) + (secondCredit s t).card +
        2*(deep s t).card + (shallow s t).card := by
  have g := first_bound s t O lim
  have h := second_bound s t
  have r := shallow_bound s t
  have e : ((deep s t).card:ℤ) = (matrix s t).z := by
    rw [deep,Finset.card_image_of_injective _ deep_inj]
    rfl
  dsimp only at h
  unfold Matrix.credit
  omega

end SquareFold.Units.Bonus
