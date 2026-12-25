module

public import SquareFold.SecondCredits

/-! Every second-second edge gives an inward overlap at distance
three. Count how many have a second-only unit after excluding the
fully marked doubles already consumed by mixed edges. -/
@[expose] public section
namespace SquareFold.Units.Bonus

def deepPair (x : ℤ) := (x-2,-x-2)
def deep (s t : Finset ℤ) := (joint s t).image deepPair
def fullJoint (s t : Finset ℤ) :=
  (joint s t).filter fun x => x-2 ∈ both s t ∧ -x-2 ∈ both t s
def partialDeep (s t : Finset ℤ) := ((joint s t) \ (fullJoint s t)).image deepPair

theorem deep_inj : Function.Injective deepPair := by
  intro x y e
  have := congrArg Prod.fst e
  simp only [deepPair] at this
  omega

variable {x : ℤ} {s t : Finset ℤ}

theorem split_second (h : x ∈ seconds s t) :
    x-2 ∈ both s t ∨ x-2 ∈ late s t := by
  obtain ⟨m,pair⟩ := Finset.mem_filter.mp h
  by_cases a : x-2 ∈ marks s t
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨a,fun e => prior e pair⟩,pair,by rw [show x-2+2=x by omega]; exact m⟩)
  exact Or.inr (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨h,a⟩,rfl⟩)

theorem deep_sub (s t : Finset ℤ) : deep s t ⊆ heads s ×ˢ heads t := by
  intro p h
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨m,b⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_product.mpr ⟨pair_head (Finset.mem_filter.mp m).2,pair_head b⟩

theorem partial_sub (s t : Finset ℤ) : partialDeep s t ⊆ rest s t := by
  intro p h
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨j,no⟩ := Finset.mem_sdiff.mp hx
  simp only [rest,Finset.mem_union,deepPair,Finset.mem_product]
  rcases split_second (Finset.mem_filter.mp j).1 with a|a <;>
    rcases split_second (Finset.mem_filter.mp (joint_rev j)).1 with b|b
  · exact (no (Finset.mem_filter.mpr ⟨j,a,b⟩)).elim
  · exact Or.inl (Or.inr ⟨Finset.mem_union_left _ a,b⟩)
  · exact Or.inl (Or.inl ⟨a,Finset.mem_union_left _ b⟩)
  exact Or.inr ⟨a,b⟩

theorem full_symm (s t : Finset ℤ) : (fullJoint s t).card = (fullJoint t s).card := by
  have flip {s t : Finset ℤ} {x : ℤ} (h : x ∈ fullJoint s t) : -x ∈ fullJoint t s := by
    obtain ⟨j,a,b⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨joint_rev j,b,by rw [neg_neg]; exact a⟩
  exact Finset.card_bij (fun x _ => -x) (fun _ => flip)
    (fun _ _ _ _ h => by omega) (fun x h => ⟨_,flip h,by omega⟩)

theorem full_limit (s t : Finset ℤ) :
    (fullJoint s t).card + (mixedPair s t).card ≤ (both s t).card := by
  have dis : Disjoint (fullJoint s t) (mixedPair s t) := by
    rw [Finset.disjoint_left]
    intro x h g
    exact prior (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      (Finset.mem_filter.mp g).2
  rw [← Finset.card_union_of_disjoint dis]
  apply Finset.card_le_card_of_injOn (fun x => x-2)
  · intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact (Finset.mem_filter.mp h).2.1
    exact mixed_full h
  intro x _ y _ eq
  dsimp at eq
  omega

theorem partial_bound (s t : Finset ℤ) :
    max 0 ((matrix s t).z - min (matrix s t).f (matrix s t).g + (matrix s t).h) ≤
      ((partialDeep s t).card:ℤ) := by
  have a := full_limit s t
  have b := full_limit t s
  rw [full_symm t s,mixed_eq t s] at b
  rw [partialDeep,Finset.card_image_of_injective _ deep_inj,
    Finset.card_sdiff_of_subset (show fullJoint s t ⊆ joint s t from Finset.filter_subset _ _)]
  simp only [matrix]
  omega

end SquareFold.Units.Bonus
