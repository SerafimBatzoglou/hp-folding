module

public import HP3D.SideReports

/-! Retain the old plane, exchange tips and all surviving moved sites. The old tips of replaced pairs are temporary bookkeeping only. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Flank

variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {b : Chart} {f : Flags} {q : Token}

open Relay Endcap
variable {h : r+s.len ≤ a.length} {J I : Finset Ix} {B : Finset Site} {p : Ix → Prop}

def restSet (B : Finset Site) (I J : Finset Ix) := (B \ J.image apex) \ I.image Swap.tipAt

structure Paid (h : r+s.len ≤ a.length) (b : Chart) (I J : Finset Ix)
    (p : Ix → Prop) (B : Finset Site) : Prop where
  keeps : Keeps h p I (B ∪ J.image moved)
  selected : ∀ z ∈ J, Ready h b z
  erased : I ⊆ Release.losses h
  tips : J.image apex ⊆ B

namespace Paid
variable (v : Paid h b I J p B)
include v

theorem plane {x : Site} (e : x ∈ s.plane) (n : x ∉ (remain h (Relay.joint h p)).image old) :
    x ∈ restSet B I J := by
  obtain ⟨f,y⟩ := mem_sdiff.mp (v.keeps.stations (mem_sdiff.mpr ⟨e,n⟩))
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨?_,?_⟩,y⟩
  · rcases mem_union.mp f with t|t
    · exact t
    obtain ⟨i,_,rfl⟩ := mem_image.mp t
    exact (moved_not _ _ e).elim
  intro t
  obtain ⟨i,_,rfl⟩ := mem_image.mp t
  exact moved_not _ _ e

theorem untouched {i : Ix} (k : i.1 ≤ s.last) (d : ¬Release.removed h i) :
    old i ∈ restSet B I J := by
  apply v.plane
  · have a : s.band i.2 := not_not.mp fun u => d (.inl u)
    rw [s.plane_eq]
    exact mem_image_of_mem old (grid_mem.mpr ⟨k,by unfold band at a; omega⟩)
  intro w
  obtain ⟨j,g,e⟩ := mem_image.mp w
  obtain rfl := old_inj e
  exact d (mem_filter.mp (mem_filter.mp g).1).2

theorem exchanges : I.image Swap.tipAt ⊆ B \ J.image apex := by
  intro x e
  have t := Swap.tips v.keeps.ready v.keeps.swaps e
  refine mem_sdiff.mpr ⟨?_,disjoint_left.mp (distant v.selected v.keeps.ready v.erased).symm e⟩
  obtain ⟨i,g,rfl⟩ := mem_image.mp e
  have u := (v.keeps.ready i g).prev
  have m := Relay.outside (i:=Fund.diag i) t fun a d => u (v.keeps.deleted _ a d)
  rcases mem_union.mp m with a|a
  · exact a
  obtain ⟨j,n,y⟩ := mem_image.mp a
  have z : j = Fund.diag i := moved_inj y
  rw [← z] at u
  exact (u (mem_filter.mp (v.selected j n).deleted).2).elim

theorem still_moved {i : Ix} (g : i ∈ moving h (Relay.joint h p)) (m : i ∉ J) :
    moved i ∈ restSet B I J \ s.plane := by
  obtain ⟨e,t⟩ := mem_filter.mp g
  have y : ¬back h i := fun a => t (.inl a)
  have x := Swap.distinct v.keeps.ready (mem_filter.mpr ⟨e,y⟩)
  obtain ⟨l,u,w,d⟩ := mem_filter.mp e
  have a := Endcap.displaced_at h v.keeps.background (grid_mem.mp l).1 (inner_ok u) w y d
  have f := Relay.outside (i:=i) a (fun _ q => t (.inr q))
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨?_,?_⟩,x⟩,moved_not _ _⟩
  · rcases mem_union.mp f with z|z
    · exact z
    obtain ⟨j,g,r⟩ := mem_image.mp z
    exact (m (moved_inj r ▸ g)).elim
  intro b
  obtain ⟨j,r,k⟩ := mem_image.mp b
  have z : near j = i := moved_inj k
  subst i
  exact (v.selected j r).near _ (by simp [neighbors]) (mem_image_of_mem old (Release.save_sub h e))

end Paid

end Flank
end
end HP3D.Lower.Patch
