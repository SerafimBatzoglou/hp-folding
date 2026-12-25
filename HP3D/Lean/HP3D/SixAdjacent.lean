module

public import HP3D.SixPartition

/-! Horizontal missing-site edges. A width-two double cut contributes one within its chunk. Facing endpoints contribute the cut and mark pairs between chunks. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows
noncomputable section
namespace Missing

variable {x b z : ℤ} {l : List Chunk} {c : Chunk} {f : Bool}

theorem neighbor (z x : ℤ) (f : Bool) : Adj (loc z f x) (loc z f (x+1)) := by
  apply (step_delta _ _).mpr
  simp only [px,py,pz,add_sub_cancel_left,sub_self]
  decide +kernel

theorem link_one {A B : Finset Site} {p q : Site} (a : p ∈ A) (b : q ∈ B)
    (e : Adj p q) : 1 ≤ links A B := by
  rw [← bonds_card]
  exact card_pos.mpr ⟨(p,q),bond_mem.mpr ⟨a,b,e⟩⟩

theorem one_link {A : Finset Site} {p q : Site} (a : p ∈ A) (b : q ∈ A)
    (e : Adj p q) : 2 ≤ volume A := by
  have n : p ≠ q := by
    rintro rfl
    rw [Adj,sub_self] at e
    exact (by decide : (0:Site) ∉ dirs) e
  have d : Disjoint ({p} : Finset Site) {q} := by simp [n]
  have k := volume_mono (union_subset (singleton_subset_iff.mpr a) (singleton_subset_iff.mpr b))
  rw [volume_union d] at k
  have := link_one (mem_singleton_self p) (mem_singleton_self q) e
  omega

theorem layer_at (h : x ∈ mask f b l) : loc z f x ∈ layer l b z f := mem_image_of_mem _ h

theorem layer_west (h : west f c=true) : loc z f b ∈ layer (c::l) b z f :=
  layer_at (mem_union_left _ (at_one.mpr (.inl ⟨rfl,h⟩)))

theorem layer_east (h : east f c=true) : loc z f (b+c.n-1) ∈ layer (c::l) b z f :=
  layer_at (mem_union_left _ (at_one.mpr (.inr ⟨rfl,h⟩)))

def within (f : Bool) (c : Chunk) := if f then 0 else short c
def beside (f : Bool) := if f then markPair else cutPair

theorem internal (b z : ℤ) (c : Chunk) (f : Bool) :
    2*within f c ≤ volume (layer [c] b z f) := by
  cases f
  · change 2*short c ≤ _
    by_cases g : short c=1
    · obtain ⟨n,u,v⟩ := (internal_cut c).mp g
      have a := layer_east (z:=z) (b:=b) (f:=false) (c:=c) (l:=[]) v
      rw [show b+(c.n:ℤ)-1=b+1 by omega] at a
      rw [g,mul_one]
      exact one_link (layer_west (c:=c) u) a (neighbor ..)
    have r : short c=0 := by unfold short at *; split_ifs at * <;> omega
    simp [r]
  exact Nat.zero_le _

theorem crossing (b z : ℤ) (c d : Chunk) (l : List Chunk) (f : Bool) :
    beside f c d ≤ links (layer [c] b z f) (layer (d::l) (b+c.n) z f) := by
  have g : beside f c d = (east f c && west f d).toNat := by cases f <;> rfl
  rw [g]
  by_cases h : (east f c && west f d) = true
  · rw [h]
    have e := Bool.and_eq_true _ _ |>.mp h
    have a := neighbor z (b+c.n-1) f
    rw [sub_add_cancel] at a
    exact link_one (layer_east e.1) (layer_west e.2) a
  simp [Bool.eq_false_iff.mpr h]

end Missing
end

end Tiles

end HP3D.Profile.Runs
