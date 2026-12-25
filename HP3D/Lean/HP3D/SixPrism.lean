module

public import HP3D.SixRemoval

/-! A full six-level rectangular FCC board. Both outer layers have degree at most nine. Compute the exact available fan at any interior column. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows Missing
noncomputable section
namespace Prism

def heights : Finset ℤ := Icc (-2) 3

def pos (p : ℤ × ℤ × ℤ) := site (pt p.1 p.2.2 p.2.1)

theorem inj : Function.Injective pos := by
  intro a b e
  have h := site_injective e
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 2) (congrFun h 1))

def slab (w n : ℕ) : Finset Site :=
  (Ico (0:ℤ) w ×ˢ Ico (0:ℤ) n ×ˢ heights).image pos

variable {w n : ℕ} {p : Cell}

theorem mem : site p ∈ slab w n ↔
    0 ≤ p 0 ∧ p 0 < w ∧ 0 ≤ p 2 ∧ p 2 < n ∧ -2 ≤ p 1 ∧ p 1 ≤ 3 := by
  constructor
  · intro h
    obtain ⟨⟨x,z,y⟩,e,g⟩ := mem_image.mp h
    rw [← site_injective g]
    simpa [heights,and_assoc] using e
  rintro ⟨l,r,a,b,c,d⟩
  exact mem_image.mpr ⟨(p 0,p 2,p 1),by simp [heights,l,r,a,b,c,d],
    congrArg site (extCell rfl rfl rfl)⟩

theorem coords {a : Site} (e : a ∈ slab w n) : ∃ q, site q=a := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp e
  exact ⟨_,rfl⟩

theorem count (w n : ℕ) : (slab w n).card = 6*(w*n) := by
  rw [slab,card_image_of_injective _ inj,card_product,card_product,
    show heights.card=6 by decide +kernel]
  simp [Int.card_Ico]
  ring

def fan (y : ℤ) := dirs.filter fun d => -4 ≤ 2*y+twice d 1 ∧ 2*y+twice d 1 ≤ 6

theorem total_fan : (∑ y ∈ heights, (fan y).card) = 66 := by decide +kernel

theorem outside (e : p 1= -2 ∨ p 1=3) :
    (FccHP.star (site p) ∩ slab w n).card ≤ 9 := by
  have h : FccHP.star (site p) ∩ slab w n ⊆ (fan (p 1)).image (site p + ·) := by
    intro x hx
    obtain ⟨a,d⟩ := mem_inter.mp hx
    obtain ⟨u,rfl⟩ := coords d
    have := mem.mp d
    refine mem_image.mpr ⟨site u-site p,mem_filter.mpr ⟨mem_star.mp a,?_⟩,add_sub_cancel ..⟩
    rw [← site_sub,twice_site,Pi.sub_apply]
    omega
  apply (card_le_card h).trans
  apply card_image_le.trans
  rcases e with g|g <;> rw [g] <;> decide +kernel

theorem interior (l : 1 ≤ p 0) (r : p 0+1 < w) (a : 1 ≤ p 2) (b : p 2+1 < n) :
    (fan (p 1)).card ≤ (FccHP.star (site p) ∩ slab w n).card := by
  rw [← card_image_of_injective _ (add_right_injective (site p))]
  apply card_le_card
  intro x h
  obtain ⟨d,k,rfl⟩ := mem_image.mp h
  obtain ⟨g,j⟩ := mem_filter.mp k
  have e : site (cell d)=d := site_cell ((show ∀ t ∈ dirs, OnFCC t by decide) _ g)
  have t := adj_add g (site p)
  have f : Step p (p+cell d) := by rw [Step,site_add,e]; exact t
  refine mem_inter.mpr ⟨mem_star.mpr t,?_⟩
  have u := f.bound 0
  have v := f.bound 2
  have c := twice_site (cell d) 1
  rw [e] at c
  rw [← e,← site_add,mem]
  simp only [Pi.add_apply] at *
  omega

end Prism
end

end Tiles

end HP3D.Profile.Runs
