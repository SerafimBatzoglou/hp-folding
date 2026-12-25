module

public import CubicHP.AllMiddles

/-! Bound the total number of H neighbors in terms of the exact
    nonconsecutive score, allowing one extra bond per triple middle. -/
@[expose] public section
namespace CubicHP.Build
open Letter
variable {w : Word} (f : Fold w)

def hydros := (hs w).image f.pos
def nearH (x : Site) := star x ∩ hydros f

theorem mem_hydros {x : Site} : x ∈ hydros f ↔ f.Occupied x := Finset.mem_image

theorem hydro_count : (hydros f).card = (hs w).card :=
  Finset.card_image_of_injective _ f.unique

theorem neighbors_local (i : Idx w) : nearH f (f.pos i) ⊆ f.localSites i := by
  intro y hy
  obtain ⟨edge,hot⟩ := Finset.mem_inter.mp hy
  obtain ⟨j,hj,rfl⟩ := (mem_hydros f).mp hot
  apply Finset.mem_image_of_mem
  by_cases a : Along i j
  · exact Finset.mem_union_left _ (mem_backbone.mpr a)
  · exact Finset.mem_union_right _ (f.mem_mates.mpr ⟨hj,a,mem_star.mp edge⟩)

theorem terminal_count {i : Idx w} (cap : Capped w) (term : Terminal i) :
    (nearH f (f.pos i)).card + 1 ≤ 2 + (f.mates i).card := by
  obtain ⟨h,p,a,pol⟩ := term
  have miss : f.pos p ∉ nearH f (f.pos i) := by
    intro hit
    obtain ⟨j,hj,eq⟩ := (mem_hydros f).mp (Finset.mem_inter.mp hit).2
    obtain rfl := f.unique eq
    rw [mem_hs,pol] at hj
    contradiction
  have mem : f.pos p ∈ f.localSites i := Finset.mem_image_of_mem _
    (Finset.mem_union_left _ (mem_backbone.mpr a))
  have b := Finset.card_le_card (Finset.insert_subset mem (neighbors_local f i))
  rwa [Finset.card_insert_of_notMem miss,f.card_local cap h] at b

theorem neighbors_total (cap : Capped w) :
    ∑ x ∈ hydros f, (nearH f x).card ≤ 2*f.score + (hs w).card + (mids w).card := by
  have one (i : Idx w) (hi : i ∈ hs w) :
      (nearH f (f.pos i)).card ≤ (f.mates i).card + 1 + if i ∈ mids w then 1 else 0 := by
    split
    · have := (Finset.card_le_card (neighbors_local f i)).trans (f.card_local cap hi).le
      omega
    · rcases terminal_or_middle hi with t|m
      · have := terminal_count f cap t
        omega
      · exact False.elim (by exact (by assumption : i ∉ mids w) (mem_mids.mpr m))
  have count : (hs w).filter (· ∈ mids w) = mids w := by
    ext i
    rw [Finset.mem_filter,mem_mids]
    exact ⟨And.right,fun h => ⟨h.1,h⟩⟩
  rw [hydros,Finset.sum_image f.unique.injOn]
  refine (Finset.sum_le_sum one).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,count,f.sum_mates]
  simp

end CubicHP.Build
