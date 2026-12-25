module

public import SquareFold.CutSum

/-! Opening distances one and three. First sites in the two
opposing coordinates sum to zero or two at these distances. -/
@[expose] public section
namespace SquareFold.Units

variable {s t : Finset ℤ} {x : ℤ}

def near (s t : Finset ℤ) (k : ℤ) :=
  firsts s t ∩ reflect k (firsts t s)

theorem in_near {k : ℤ} : x ∈ near s t k ↔ x ∈ firsts s t ∧ k-x ∈ firsts t s := by
  rw [near,Finset.mem_inter,reflected]

theorem near_symm (s t : Finset ℤ) (k : ℤ) : (near s t k).card = (near t s k).card := by
  have flip {s t : Finset ℤ} {x : ℤ} (h : x ∈ near s t k) : k-x ∈ near t s k := by
    rw [in_near,show k-(k-x)=x by omega]
    exact (in_near.mp h).symm
  exact Finset.card_bij (fun x _ => k-x) (fun _ => flip)
    (fun _ _ _ _ h => by omega) (fun x h => ⟨_,flip h,by omega⟩)

theorem marked_flip : -x ∈ marks t s ↔ x ∈ marks s t := by
  simp only [marks,Finset.mem_filter,neg_neg,and_comm]

theorem first_count (s t : Finset ℤ) : (firsts s t).card =
    (both s t).card + (short s t).card + (long s t).card := by
  have a : (both s t).card+(firstOnly s t).card = (firsts s t).card :=
    Finset.card_filter_add_card_filter_not _
  have b : (short s t).card+(long s t).card = (firstOnly s t).card :=
    Finset.card_filter_add_card_filter_not _
  omega

theorem firsts_sub (s t : Finset ℤ) : firsts s t ⊆ heads s :=
  fun _ h => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩

theorem near_one (s t : Finset ℤ) :
    ((near s t 0).card:ℤ) = (matrix s t).firstFirst := by
  let u := seconds s t
  let v := reflect 0 (seconds t s)
  have meet : u ∩ v = joint s t := by
    ext x
    simp only [u,v,Finset.mem_inter,reflected,zero_sub,joint,seconds,Finset.mem_filter,
      marked_flip]
    tauto
  have split : near s t 0 = marks s t \ (u ∪ v) := by
    ext x
    simp only [u,v,in_near,Finset.mem_sdiff,Finset.mem_union,reflected,zero_sub,firsts,
      seconds,Finset.mem_filter,marked_flip]
    tauto
  have sub : u ∪ v ⊆ marks s t := by
    intro x h
    rcases Finset.mem_union.mp h with h|h
    · exact (Finset.mem_filter.mp h).1
    rw [show v = reflect 0 (seconds t s) by rfl,reflected,zero_sub] at h
    exact marked_flip.mp (Finset.mem_filter.mp h).1
  have c := Finset.card_union_add_card_inter u v
  rw [meet] at c
  have eq : v.card = (seconds t s).card := reflect_card _ _
  have a : u.card = (both s t).card + (alone s t).card := seconds_count s t
  have b := seconds_count t s
  have := Finset.card_le_card sub
  rw [split,Finset.card_sdiff_of_subset sub]
  simp only [Middle.Matrix.firstFirst,matrix]
  omega

theorem near_short (h : x ∈ near s t 2) : x-2 ∈ s := by
  have m := (Finset.mem_filter.mp (in_near.mp h).2).1
  have r := (Finset.mem_filter.mp m).2
  rw [show -(2-x)=x-2 by omega] at r
  exact r

theorem near_twice (h : x ∈ near s t 2) (e : x ∈ near s t 0) : x ∈ short s t := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(in_near.mp h).1,?_⟩,near_short h⟩
  rintro ⟨_,m⟩
  have a := (in_near.mp e).2
  have b := (in_near.mp h).2
  rw [zero_sub] at a
  have absent := (Finset.mem_filter.mp a).2
  have site := (Finset.mem_filter.mp (Finset.mem_filter.mp a).1).1
  have other := (Finset.mem_filter.mp m).2
  rw [show -(x+2)= -x-2 by omega] at other
  apply absent
  rw [criterion,show -x-2+2= -x by omega]
  refine ⟨other,site,?_⟩
  have := (Finset.mem_filter.mp b).2
  rwa [show 2-x-2= -x by omega] at this

theorem near_bounds (s t : Finset ℤ) :
    (near s t 2).card + (longBoth s t).card ≤ (both s t).card + (short s t).card ∧
    (near s t 2).card + (near s t 0).card ≤ (firsts s t).card + (short s t).card := by
  constructor
  · have d : Disjoint (near s t 2) (longBoth s t) :=
      Finset.disjoint_left.mpr fun _ h g => (Finset.mem_filter.mp g).2 (near_short h)
    have sub : near s t 2 ∪ longBoth s t ⊆ both s t ∪ short s t := by
      intro x hx
      rcases Finset.mem_union.mp hx with h|h
      · by_cases pair : x ∈ pairs s ∧ x+2 ∈ marks s t
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(in_near.mp h).1,pair⟩)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨(in_near.mp h).1,pair⟩,near_short h⟩)
      exact Finset.mem_union_left _ (Finset.mem_filter.mp h).1
    rw [← Finset.card_union_of_disjoint d]
    exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [← Finset.card_union_add_card_inter]
  apply Nat.add_le_add <;> apply Finset.card_le_card
  · exact Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  intro x h
  exact near_twice (Finset.mem_inter.mp h).1 (Finset.mem_inter.mp h).2

end SquareFold.Units
