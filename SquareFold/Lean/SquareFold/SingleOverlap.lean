module

public import SquareFold.DeepOverlap

/-! A second-only edge that does not meet a second site meets a
singleton. Reserve both credits for this pair, distinctly from all
the distance-three overlaps. -/
@[expose] public section
namespace SquareFold.Units.Bonus

variable (s t : Finset ℤ)

def oneSide := (alone s t \ joint s t).image (fun x => (x-2,-x))
def shallow := oneSide s t ∪ (oneSide t s).image Prod.swap
def compulsory := shallow s t ∪ partialDeep s t

theorem side_sub : oneSide s t ⊆ late s t ×ˢ solos t s := by
  intro p h
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨a,j⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨sec,m⟩ := Finset.mem_filter.mp a
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_image.mpr ⟨x,a,rfl⟩,Finset.mem_filter.mpr ⟨marked_flip.mpr
    (Finset.mem_filter.mp sec).1,fun e => j (Finset.mem_filter.mpr ⟨sec,e⟩),?_⟩⟩
  intro b
  have g := mixed_full (s := s) (t := t) (x := x) (Finset.mem_filter.mpr ⟨sec,b⟩)
  exact m (Finset.mem_filter.mp (Finset.mem_filter.mp g).1).1

theorem shallow_sub : shallow s t ⊆ rest s t := by
  intro p h
  apply Finset.mem_union_left
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨a,b⟩ := Finset.mem_product.mp (side_sub _ _ h)
    exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨a,Finset.mem_union_right _ (solo_sub b)⟩)
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨a,b⟩ := Finset.mem_product.mp (side_sub _ _ hq)
  exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_union_right _ (solo_sub b),a⟩)

theorem side_dis : Disjoint (oneSide s t) ((oneSide t s).image Prod.swap) := by
  rw [Finset.disjoint_left]
  intro p h g
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp g
  have a := (Finset.mem_product.mp (side_sub _ _ h)).1
  have b := (Finset.mem_product.mp (side_sub _ _ hq)).2
  exact Finset.disjoint_left.mp (late_dis s t) a (long_sub s t (solo_sub b))

theorem side_bound : max 0 (((alone s t).card:ℤ)-(joint s t).card) ≤
    ((oneSide s t).card:ℤ) := by
  rw [oneSide,Finset.card_image_of_injective]
  · have := Finset.card_sdiff_add_card_inter (alone s t) (joint s t)
    have := Finset.card_le_card (show alone s t ∩ joint s t ⊆ joint s t
      from Finset.inter_subset_right)
    omega
  intro x y e
  have := congrArg Prod.snd e
  dsimp at this
  omega

theorem shallow_bound : (matrix s t).singles ≤ ((shallow s t).card:ℤ) := by
  have a := side_bound s t
  have b := side_bound t s
  rw [joint_eq t s] at b
  rw [shallow,Finset.card_union_of_disjoint (side_dis _ _),
    Finset.card_image_of_injective _ Prod.swap_injective,Nat.cast_add]
  exact add_le_add a b

theorem distance {p : ℤ × ℤ} (h : p ∈ shallow s t) : p.1 + p.2 = -2 := by
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    dsimp
    omega
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hq
  dsimp
  omega

theorem compulsory_bound :
    (matrix s t).singles +
      max 0 ((matrix s t).z - min (matrix s t).f (matrix s t).g + (matrix s t).h) ≤
      ((compulsory s t).card:ℤ) := by
  have d : Disjoint (shallow s t) (partialDeep s t) := by
    rw [Finset.disjoint_left]
    intro p h g
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp g
    have := distance _ _ h
    dsimp only [deepPair] at this
    omega
  rw [compulsory,Finset.card_union_of_disjoint d,Nat.cast_add]
  exact add_le_add (shallow_bound s t) (partial_bound s t)

theorem compulsory_sub : compulsory s t ⊆ rest s t :=
  Finset.union_subset (shallow_sub s t) (partial_sub s t)

end SquareFold.Units.Bonus
