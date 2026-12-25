module

public import SquareFold.FreeDouble
public import SquareFold.RunBudget

/-! When Y is tiled by doubles, the same physical site cannot
start a pair in both directions. Charge the two sets of full
Y doubles to distinct X adjacencies. -/
@[expose] public section
namespace SquareFold.Units
variable {s t : Finset ℤ} {x c : ℤ}

theorem tiled_cover (eq : 2*count s = s.card) (h : x ∈ s) :
    x ∈ pairs s ∨ x-2 ∈ pairs s := by
  have sub : heads s ⊆ pairs s := by
    have a : pairs s ⊆ heads s := fun _ m => pair_head m
    have e := Finset.eq_of_subset_of_card_le a (by
      rw [card_heads]
      have := pair_count s
      omega)
    exact le_of_eq e.symm
  exact or_iff_not_imp_right.mpr fun a => sub (Finset.mem_filter.mpr ⟨h,a⟩)

theorem opposite_starts (eq : 2*count s = s.card) (h : x ∈ pairs s) :
    c-x ∉ pairs (reflect c s) := by
  intro bad
  let D := (pairs s).filter fun z => c-z ∈ pairs (reflect c s)
  have ne : D.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨h,bad⟩⟩
  let v := D.max' ne
  obtain ⟨i,j⟩ := Finset.mem_filter.mp (show v ∈ D from Finset.max'_mem _ _)
  have e : 2*count (reflect c s) = (reflect c s).card := by
    rw [reverse_count,reflect_card,eq]
  have one := tiled_cover e (reflected.mpr
    (by rw [show c-(c-v-2)=v+2 by omega]; exact finish i) :
    c-v-2 ∈ reflect c s)
  have a := one.resolve_left (fun k => prior k j)
  rw [show c-v-2-2=c-(v+4) by omega] at a
  have b := reflected.mp (start a)
  rw [sub_sub_cancel] at b
  have next := (tiled_cover eq b).resolve_right (by
    rw [show v+4-2=v+2 by omega]
    exact apart i)
  exact (show v < v+4 by omega).not_ge
    (Finset.le_max' D (v+4) (Finset.mem_filter.mpr ⟨next,a⟩))

def links (s : Finset ℤ) := s.filter fun x => x-2 ∈ s

theorem links_bound (s t : Finset ℤ) :
    (links s).card + (Bonus.longD s t).card ≤ 2*(pairs s).card := by
  have sub : links s ⊆ (pairs s \ Bonus.longD s t) ∪ (pairs s).image (fun z => z+2) := by
    intro z m
    obtain ⟨p,q⟩ := Finset.mem_filter.mp m
    by_cases a : z ∈ pairs s
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨a,
        fun k => (Finset.mem_filter.mp k).2.2 q⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z-2,by
      rw [criterion,show z-2+2=z by omega]; exact ⟨q,p,a⟩,by omega⟩)
  have k := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have a : Bonus.longD s t ⊆ pairs s := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset a] at k
  have := Finset.card_le_card a
  have := Finset.card_image_le (s := pairs s) (f := fun z => z+2)
  omega

theorem link_charge (h : x ∈ both t s) : -x ∈ links s := by
  obtain ⟨p,_,q⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp p).1).2,by
    rw [show -x-2= -(x+2) by omega]; exact (Finset.mem_filter.mp q).2⟩

theorem two_readings (s t : Finset ℤ) (eq : 2*count t = t.card) :
    (both t s).card + (both (reflect (-2) t) (reflect 0 s)).card +
      (Bonus.longD s t).card ≤ 2*(pairs s).card := by
  let D := (both t s).image (fun z => -z)
  let E := (both (reflect (-2) t) (reflect 0 s)).image (fun z => z+2)
  have d : Disjoint D E := by
    rw [Finset.disjoint_left]
    intro z i j
    obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp i
    obtain ⟨b,n,k⟩ := Finset.mem_image.mp j
    exact opposite_starts (c := -2) eq (Finset.mem_filter.mp m).2.1
      (by rw [show -2-a=b by omega]; exact (Finset.mem_filter.mp n).2.1)
  have sub : D ∪ E ⊆ links s := by
    intro z h
    rcases Finset.mem_union.mp h with i|j
    · obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp i
      exact link_charge m
    obtain ⟨b,n,rfl⟩ := Finset.mem_image.mp j
    obtain ⟨u,v⟩ := Finset.mem_filter.mp (link_charge n)
    exact Finset.mem_filter.mpr ⟨by
      rw [show b+2=0-(-b-2) by omega]; exact reflected.mp v,by
      rw [show b+2-2=0- -b by omega]; exact reflected.mp u⟩
  have k := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint d] at k
  have a : D.card = (both t s).card := Finset.card_image_of_injective _
    (by intro x y h; change -x = -y at h; omega)
  have b : E.card = (both (reflect (-2) t) (reflect 0 s)).card :=
    Finset.card_image_of_injective _ (by intro x y h; change x+2=y+2 at h; omega)
  have := links_bound s t
  omega

end SquareFold.Units
