module

public import SquareFold.ShortStops

/-! The two products earning first credit. Use coordinates increasing
along each arm separately. The second-only class is indexed here by
its first site, as required for cut accounting. -/
@[expose] public section
namespace SquareFold.Units.Bonus

variable (s t : Finset ℤ)

def late := (alone s t).image (· - 2)
def hits := firsts s t ∪ late s t
def good := both s t ∪ long s t
def tight := both s t ∪ short s t
def front := firsts s t ×ˢ firsts t s
def rest := (late s t ×ˢ good t s) ∪ (good s t ×ˢ late t s) ∪ (late s t ×ˢ late t s)

theorem late_card : (late s t).card = (alone s t).card :=
  Finset.card_image_of_injective _ (by intro a b h; change a-2=b-2 at h; omega)

theorem late_sub : late s t ⊆ heads s := by
  intro x h
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  exact pair_head (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2

theorem late_dis : Disjoint (late s t) (firsts s t) := by
  rw [Finset.disjoint_left]
  intro x h g
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  exact (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp g).1

theorem hits_sub : hits s t ⊆ heads s := Finset.union_subset (firsts_sub _ _) (late_sub _ _)

theorem hits_card : ((hits s t).card : ℤ) = (marks s t).card - ((both s t).card:ℤ) := by
  rw [hits,Finset.card_union_of_disjoint (late_dis _ _).symm,late_card,first_count]
  have := total s t
  omega

theorem both_sub : both s t ⊆ firsts s t := Finset.filter_subset _ _
theorem short_sub : short s t ⊆ firsts s t := fun _ h =>
  (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
theorem long_sub : long s t ⊆ firsts s t := fun _ h =>
  (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
theorem good_sub : good s t ⊆ firsts s t := Finset.union_subset (both_sub _ _) (long_sub _ _)
theorem tight_sub : tight s t ⊆ firsts s t := Finset.union_subset (both_sub _ _) (short_sub _ _)
theorem full_sub : longBoth s t ⊆ both s t := Finset.filter_subset _ _

theorem both_long : Disjoint (both s t) (long s t) :=
  Finset.disjoint_left.mpr fun _ h g =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp g).1).2 (Finset.mem_filter.mp h).2

theorem both_short : Disjoint (both s t) (short s t) :=
  Finset.disjoint_left.mpr fun _ h g =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp g).1).2 (Finset.mem_filter.mp h).2

theorem short_long : Disjoint (short s t) (long s t) :=
  Finset.disjoint_left.mpr fun _ h g => (Finset.mem_filter.mp g).2 (Finset.mem_filter.mp h).2

theorem front_rest : Disjoint (front s t) (rest s t) := by
  simp only [front,rest,Finset.disjoint_union_right,Finset.disjoint_product]
  exact ⟨⟨Or.inl (late_dis _ _).symm,Or.inr (late_dis _ _).symm⟩,Or.inl (late_dis _ _).symm⟩

theorem eligible : front s t ∪ rest s t ⊆ hits s t ×ˢ hits t s := by
  have gf (a b : Finset ℤ) : good a b ⊆ hits a b :=
    (good_sub a b).trans Finset.subset_union_left
  exact Finset.union_subset (Finset.product_subset_product
    Finset.subset_union_left Finset.subset_union_left)
    (Finset.union_subset (Finset.union_subset
      (Finset.product_subset_product Finset.subset_union_right (gf t s))
      (Finset.product_subset_product (gf s t) Finset.subset_union_right))
      (Finset.product_subset_product Finset.subset_union_right Finset.subset_union_right))

theorem rest_card : ((rest s t).card:ℤ) =
    (alone s t).card * ((both t s).card + ((long t s).card:ℤ)) +
    (alone t s).card * ((both s t).card + ((long s t).card:ℤ)) +
    ((alone s t).card:ℤ) * (alone t s).card := by
  have dis (a b : Finset ℤ) : Disjoint (late a b) (good a b) :=
    (late_dis a b).mono_right (good_sub a b)
  rw [rest,Finset.card_union_of_disjoint,Finset.card_union_of_disjoint]
  · simp only [good,Finset.card_union_of_disjoint (both_long _ _),Finset.card_product,
      late_card,Nat.cast_add,Nat.cast_mul]
    ring
  · exact Finset.disjoint_product.mpr (Or.inl (dis s t))
  rw [Finset.disjoint_union_left,Finset.disjoint_product,Finset.disjoint_product]
  exact ⟨Or.inr (dis _ _).symm,Or.inl (dis _ _).symm⟩

end SquareFold.Units.Bonus
