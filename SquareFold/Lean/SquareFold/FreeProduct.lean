module

public import SquareFold.FreeDouble

/-! Count the two disjoint supplementary products in the same
marked comparison, paying for possible openings separately. -/
@[expose] public section
namespace SquareFold.Units.Bonus

variable {s t U V : Finset ℤ}

def inside (s t U V : Finset ℤ) := (U ×ˢ V).filter fun p =>
  ¬ Cuts.opens (heads s) (reflect (-1) (heads t)) (common p)

def spare (i j : ℤ) := max 0 (i*j-i-j)

theorem inside_sub (a : U ⊆ heads s) (b : V ⊆ heads t) :
    inside s t U V ⊆ heads s ×ˢ heads t :=
  (Finset.filter_subset _ _).trans (Finset.product_subset_product a b)

theorem inside_count (d : Disjoint (heads s) (reflect (-1) (heads t)))
    (a : U ⊆ heads s) (b : V ⊆ heads t) :
    spare U.card V.card ≤ ((inside s t U V).card:ℤ) := by
  let O := fun p => Cuts.opens (heads s) (reflect (-1) (heads t)) (common p)
  have e : ((U ×ˢ V).filter O).card ≤ U.card + (reflect (-1) V).card := by
    apply le_trans _ (Cuts.subproduct d a (reflect_sub b))
    apply Finset.card_le_card_of_injOn common _ common_inj.injOn
    intro p hp
    obtain ⟨h,g⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨mapped h,g⟩
  rw [reflect_card] at e
  have z : ((U ×ˢ V).filter O).card + (inside s t U V).card = (U ×ˢ V).card :=
    Finset.card_filter_add_card_filter_not _
  rw [Finset.card_product] at z
  unfold spare
  rw [← Nat.cast_mul]
  omega

def plusLeft (s t : Finset ℤ) := inside s t (longD s t) (freeD t s)
def plusRight (s t : Finset ℤ) := inside s t (freeD s t) (longD t s)

def actual (s t : Finset ℤ) (p : ℤ × ℤ) := posted s t p.1 (-1-p.2)

theorem posted_extra (p : ℤ × ℤ) (hp : p ∈ heads s ×ˢ reflect (-1) (heads t)) :
    award s t p + token (plusLeft s t) p + token (plusRight s t) p ≤ actual s t p := by
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  obtain ⟨x,y⟩ := p
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  have l : common (x,-1-z) = (x,z) := by simp [common]
  rw [award_eq,token,token,l]
  simp only [actual,sub_sub_cancel]
  by_cases a : (x,z) ∈ plusLeft s t
  · obtain ⟨h,o⟩ := Finset.mem_filter.mp a
    have i := Finset.mem_product.mp h
    have b : (x,z) ∉ plusRight s t := fun f =>
      (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp f).1).1).2 (longHit i.1)
    rw [ite_eq_left a,ite_eq_right b,add_zero]
    exact free_bonus (Or.inl i) o
  rw [ite_eq_right a,add_zero]
  split
  · rename_i b
    obtain ⟨h,o⟩ := Finset.mem_filter.mp b
    exact free_bonus (Or.inr (Finset.mem_product.mp h)) o
  rw [add_zero]
  exact posted_bound hx hz

def supplement (s t : Finset ℤ) :=
  spare (longD s t).card (freeD t s).card + spare (freeD s t).card (longD t s).card

theorem supplemented (d : Disjoint (heads s) (reflect (-1) (heads t))) :
    (matrix s t).credit + supplement s t ≤
      ∑ p ∈ heads s ×ˢ reflect (-1) (heads t), actual s t p := by
  have a : longD s t ⊆ heads s := fun _ i => longHead i
  have b : freeD t s ⊆ heads t := fun _ i => freeHead i
  have c : freeD s t ⊆ heads s := fun _ i => freeHead i
  have f : longD t s ⊆ heads t := fun _ i => longHead i
  have z := Finset.sum_le_sum (s := heads s ×ˢ reflect (-1) (heads t))
    (fun p i => posted_extra p i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    tally s t (show plusRight s t ⊆ _ from inside_sub c f),
    tally s t (show plusLeft s t ⊆ _ from inside_sub a b)] at z
  have p := enough s t d
  have l := inside_count d a b
  have r := inside_count d c f
  unfold plusLeft plusRight at z
  unfold supplement
  omega

end SquareFold.Units.Bonus
