module

public import SquareFold.CreditSets

/-! Five disjoint products earning a second credit. At distance
three, only the first product can lose this credit. -/
@[expose] public section
namespace SquareFold.Units.Bonus

variable (s t : Finset ℤ)

def twicePaid :=
  (both s t ×ˢ both t s) ∪ (long s t ×ˢ firsts t s) ∪ (tight s t ×ˢ long t s) ∪
  (longBoth s t ×ˢ short t s) ∪ (short s t ×ˢ longBoth t s)

theorem twice_sub : twicePaid s t ⊆ front s t := by
  have sub (a b : Finset ℤ) := (full_sub a b).trans (both_sub a b)
  exact Finset.union_subset (Finset.union_subset (Finset.union_subset
    (Finset.union_subset (Finset.product_subset_product (both_sub _ _) (both_sub _ _))
      (Finset.product_subset_product (long_sub _ _) (Finset.Subset.refl _)))
    (Finset.product_subset_product (tight_sub _ _) (long_sub _ _)))
    (Finset.product_subset_product (sub _ _) (short_sub _ _)))
    (Finset.product_subset_product (short_sub _ _) (sub _ _))

theorem twice_card : ((twicePaid s t).card:ℤ) =
    (matrix s t).f * (matrix s t).g + (matrix s t).second := by
  have sy : ((firsts t s).card:ℤ) =
      (marks s t).card - ((both t s).card:ℤ) - (alone t s).card := by
    rw [first_count,marks_symm]
    have := total t s
    omega
  rw [twicePaid,Finset.card_union_of_disjoint,Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint,Finset.card_union_of_disjoint]
  · simp only [tight,Finset.card_product,Finset.card_union_of_disjoint (both_short _ _),
      Nat.cast_add,Nat.cast_mul,sy,Middle.Matrix.second,matrix]
    ring
  all_goals
    simp only [tight,Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_product,
      both_long,both_short,(both_long _ _).symm,(short_long _ _).symm,
      (both_short _ _).mono_left (full_sub _ _),
      (both_long _ _).symm.mono_right (full_sub _ _),true_and,and_true,or_true,true_or]

def atGap (s t : Finset ℤ) (k : ℤ) := (front s t).filter (fun p => p.1 + p.2 = k)

theorem gap_card (k : ℤ) : (atGap s t k).card = (near s t k).card := by
  apply Finset.card_bij (fun p _ => p.1)
  · rintro ⟨x,y⟩ h
    obtain ⟨mem,e⟩ := Finset.mem_filter.mp h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp mem
    exact in_near.mpr ⟨hx,by rw [show k-x=y by dsimp at e; omega]; exact hy⟩
  · rintro ⟨x,y⟩ h ⟨u,v⟩ g eq
    have := (Finset.mem_filter.mp h).2
    have := (Finset.mem_filter.mp g).2
    dsimp at *
    exact Prod.ext eq (by omega)
  intro x h
  exact ⟨(x,k-x),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (in_near.mp h),
    by dsimp; omega⟩,rfl⟩

theorem short_twice {x y : ℤ} (h : (x,y) ∈ twicePaid s t ∩ atGap s t 2) :
    x ∈ both s t \ longBoth s t ∧ y ∈ both t s \ longBoth t s := by
  obtain ⟨a,b⟩ := Finset.mem_inter.mp h
  obtain ⟨mem,e⟩ := Finset.mem_filter.mp b
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp mem
  dsimp at e
  have sx := near_short (in_near.mpr ⟨hx,by rw [show 2-x=y by omega]; exact hy⟩)
  have sy := near_short (in_near.mpr ⟨hy,by rw [show 2-y=x by omega]; exact hx⟩)
  have nx : x ∉ longBoth s t := fun h => (Finset.mem_filter.mp h).2 sx
  have ny : y ∉ longBoth t s := fun h => (Finset.mem_filter.mp h).2 sy
  have lx : x ∉ long s t := fun h => (Finset.mem_filter.mp h).2 sx
  have ly : y ∉ long t s := fun h => (Finset.mem_filter.mp h).2 sy
  simp only [twicePaid,Finset.mem_union,Finset.mem_product,lx,ly,nx,ny,
    false_and,and_false,or_false] at a
  exact ⟨Finset.mem_sdiff.mpr ⟨a.1,nx⟩,Finset.mem_sdiff.mpr ⟨a.2,ny⟩⟩

theorem short_second : ((twicePaid s t ∩ atGap s t 2).card : ℤ) ≤
    min (matrix s t).stops (min ((matrix s t).f - (matrix s t).n)
      ((matrix s t).g - (matrix s t).m)) := by
  apply le_min
  · have a := Finset.card_le_card (show twicePaid s t ∩ atGap s t 2 ⊆ atGap s t 2
      from Finset.inter_subset_right)
    rw [gap_card] at a
    exact (Int.ofNat_le.mpr a).trans (near_three s t)
  have eq {p : ℤ × ℤ} (h : p ∈ twicePaid s t ∩ atGap s t 2) : p.1+p.2=2 :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2
  apply le_min
  · have a : (twicePaid s t ∩ atGap s t 2).card ≤ (both s t \ longBoth s t).card := by
      apply Finset.card_le_card_of_injOn Prod.fst (fun p h => (short_twice _ _ h).1)
      intro p hp q hq e
      exact Prod.ext e (by have := eq hp; have := eq hq; omega)
    rw [Finset.card_sdiff_of_subset (full_sub _ _)] at a
    have := Finset.card_le_card (full_sub s t)
    simp only [matrix]
    omega
  have a : (twicePaid s t ∩ atGap s t 2).card ≤ (both t s \ longBoth t s).card := by
    apply Finset.card_le_card_of_injOn Prod.snd (fun p h => (short_twice _ _ h).2)
    intro p hp q hq e
    exact Prod.ext (by have := eq hp; have := eq hq; omega) e
  rw [Finset.card_sdiff_of_subset (full_sub _ _)] at a
  have := Finset.card_le_card (full_sub t s)
  simp only [matrix]
  omega

end SquareFold.Units.Bonus
