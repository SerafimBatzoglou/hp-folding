module

public import HP3D.SixFunded

/-! Embed cut and mark masks as actual missing sites. The five events give injectively indexed FCC bonds from one row to the next. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows
noncomputable section
namespace Missing

def depth (f : Bool) : ℤ := if f then 1 else 2
def loc (z : ℤ) (f : Bool) (x : ℤ) := site (pt x (depth f) z)

def layer (l : List Chunk) (b z : ℤ) (f : Bool) := (mask f b l).image (loc z f)
def holes (l : List Chunk) (b z : ℤ) := layer l b z false ∪ layer l b z true

variable {x y z w b : ℤ} {f g : Bool} {l : List Chunk}

theorem loc_eq (e : loc z f x = loc w g y) : x=y ∧ f=g ∧ z=w := by
  have t := site_injective e
  have a : depth f=depth g := congrFun t 1
  exact ⟨congrFun t 0,by cases f <;> cases g <;> simp [depth] at a ⊢,congrFun t 2⟩

theorem same (z : ℤ) (f : Bool) : Function.Injective (loc z f) := fun _ _ e => (loc_eq e).1

theorem exists_loc {p : Site} (e : p ∈ layer l b z f) :
    ∃ x, x ∈ mask f b l ∧ loc z f x=p := mem_image.mp e

theorem separate (l : List Chunk) (b z : ℤ) :
    Disjoint (layer l b z false) (layer l b z true) := by
  apply disjoint_left.mpr
  intro _ a t
  obtain ⟨_,_,rfl⟩ := exists_loc a
  obtain ⟨_,_,h⟩ := exists_loc t
  cases (loc_eq h).2.1

theorem member (e : x ∈ mask f b l) : loc z f x ∈ holes l b z := by
  have h : loc z f x ∈ layer l b z f := mem_image_of_mem _ e
  cases f
  · exact mem_union_left _ h
  exact mem_union_right _ h

theorem row (l : List Chunk) (b z : ℤ) : planar (holes l b z) z := by
  intro p e
  rcases mem_union.mp e with h|h <;> obtain ⟨x,_,rfl⟩ := exists_loc h <;> exact site_height _

def bond (z : ℤ) (e : ℤ × Fin 5) : Bond :=
  (loc z (low e.2) e.1,loc (z+1) (high e.2) (e.1-MaskRows.offset e.2))

theorem bond_inj (z : ℤ) : Function.Injective (bond z) := by
  rintro ⟨x,k⟩ ⟨y,m⟩ e
  obtain ⟨a,d,_⟩ := loc_eq (congrArg Prod.fst e)
  obtain ⟨h,g,_⟩ := loc_eq (congrArg Prod.snd e)
  change x=y at a
  change x-MaskRows.offset k=y-MaskRows.offset m at h
  exact Prod.ext a (MaskRows.index d g (by dsimp; omega))

theorem bond_adj (z x : ℤ) (k : Fin 5) :
    Adj (loc z (low k) x) (loc (z+1) (high k) (x-MaskRows.offset k)) := by
  apply (step_delta _ _).mpr
  simp only [px,py,pz,sub_right_comm,sub_self,zero_sub,add_sub_cancel_left]
  fin_cases k <;> decide +kernel

end Missing
end

end Tiles

end HP3D.Profile.Runs
