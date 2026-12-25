module

public import HP3D.SideLegal

/-! Three distinct retained neighbors of every new side H. Counting the translated tips by their original sources prevents overlap. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Flank

variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {b : Chart} {f : Flags} {q : Token}

open Profile.Scene

def near (z : Ix) := below.inverse.here z
def apex (z : Ix) := moved (near z)
def neighbors (z : Ix) : Finset Site :=
  {old (near z),retained (near z),upper (near z)}

structure Place (s : Slide) (z : Ix) : Prop where
  inner : s.interior z
  neighbor : s.interior (near z)
  back : nextZ (near z) = z
  face : color (near z).1 = color z.1
  height : level (near z).1 = level z.1 + side (color z.1)

variable {z : Ix} {J : Finset Ix} {B : Finset Site}

theorem place_tip (p : Place s z) (u : (s.frame z.1).port i = z.2) :
    site (knob (color z.1) (pathAt s z.1 i+(1,-1))) = apex z := by
  have d : (near z).2 = z.2 := by have a := congrArg Prod.snd p.back; exact a
  simp only [knob,pathAt,Prod.mk_add_mk,u,axis_plus (Slide.face z.1),axis_minus (Slide.face z.1),
    axis_twice,apex,moved,displaced,later,p.height,p.face,d]

theorem three (z : Ix) : (neighbors z).card = 3 := by
  have x := side_ne (Slide.face (near z).1)
  have a : old (near z) ≠ retained (near z) := by
    intro e
    have m : ((near z).2:ℤ) = later (near z).1 (near z).2 := congrFun (site_injective e) 0
    unfold later at m; omega
  have b : old (near z) ≠ upper (near z) := by
    intro e
    have m : level (near z).1 = level (near z).1+side (color (near z).1) :=
      congrFun (site_injective e) 2
    omega
  simp [neighbors,a,b,different]

theorem faces (p : Place s z) :
    neighbors z ⊆ FccHP.star (apex z) ∩ s.plane := by
  have e : old (near z) ∈ s.plane := by
    rw [s.plane_eq]
    exact mem_image_of_mem old (grid_mem.mpr (index_ok p.neighbor))
  simp only [neighbors,insert_subset_iff,singleton_subset_iff,mem_inter,mem_star]
  exact ⟨⟨Swap.previous _,e⟩,⟨regular _,retained_in p.neighbor⟩,recovered _,upper_in p.neighbor⟩

theorem apex_inj (p : ∀ z ∈ J, Place s z) : Set.InjOn apex J := by
  intro i u j v e
  exact (p i u).back.symm.trans ((congrArg nextZ (moved_inj e)).trans (p j v).back)

theorem edges (p : ∀ z ∈ J, Place s z) (d : J.image apex ⊆ B)
    (u : ∀ z ∈ J, neighbors z ⊆ B) :
    volume (B \ J.image apex) + 6*J.card ≤ volume B := by
  let E := J.image apex
  have t : 3*J.card ≤ Lower.links E (B \ E) := by
    unfold Lower.links E
    rw [sum_image (apex_inj p)]
    calc
      _ = ∑ _ ∈ J, 3 := by simp [mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun i h => ?_
        rw [← three i]
        apply card_le_card
        intro y g
        obtain ⟨a,b⟩ := mem_inter.mp (faces (p i h) g)
        refine mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨u i h g,?_⟩⟩
        rintro x
        obtain ⟨j,_,rfl⟩ := mem_image.mp x
        exact moved_not _ _ b
  have a := volume_union (show Disjoint E (B \ E) from disjoint_sdiff_self_right)
  rw [union_sdiff_of_subset d] at a
  change volume (B \ E) + _ ≤ _
  omega

end Flank
end
end HP3D.Lower.Patch
