module

public import HP3D.SkewEarns

/-! Count the six fixed bar sites per level of a folded strip, allowing virtual bars beyond each end of a side. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

def spine (z : ℤ) (n : ℕ) : Finset Site :=
  (range n).biUnion fun i => Lower.bar 0 0 (z+i) 2

def pad (z : ℤ) (n : ℕ) := wall 2 (z-1) (n+1)

variable {z : ℤ} {m n : ℕ} {p : Cell} {v : Site}

theorem spine_mem :
    site p ∈ spine z n ↔ 0 ≤ p 0 ∧ p 0 ≤ 2 ∧ p 1 = 0 ∧ z ≤ p 2 ∧ p 2 < z+n := by
  simp only [spine,mem_biUnion,mem_range,bar_mem]
  constructor
  · rintro ⟨i,h,a,b,c,d⟩
    exact ⟨a,by omega,c,by omega,by omega⟩
  rintro ⟨a,b,c,d,e⟩
  exact ⟨(p 2-z).toNat,by omega,a,by omega,c,by omega⟩

theorem spine_site (h : v ∈ spine z n) : ∃ p, site p = v := by
  obtain ⟨_,_,q⟩ := mem_biUnion.mp h
  obtain ⟨_,_,rfl⟩ := mem_image.mp q
  exact ⟨_,rfl⟩

theorem spine_add (z : ℤ) (n m : ℕ) :
    spine z (n+m) = spine z n ∪ spine (z+n) m := by
  ext v
  constructor
  · intro h
    obtain ⟨p,rfl⟩ := spine_site h
    rw [spine_mem] at h
    rw [mem_union,spine_mem,spine_mem]
    omega
  intro h
  rcases mem_union.mp h with a|a <;> obtain ⟨p,rfl⟩ := spine_site a <;>
    rw [spine_mem] at a ⊢ <;> omega

theorem pad_mem :
    site p ∈ pad z n ↔ 0 ≤ p 0 ∧ p 0 ≤ 2 ∧ (p 1 = 0 ∨ p 1 = 1) ∧
      z-1 ≤ p 2 ∧ p 2 ≤ z+n := by
  rw [pad,wall_mem]
  omega

theorem pad_grows {w : ℤ} (a : w ≤ z) (b : z+n ≤ w+m) : pad z n ⊆ pad w m := by
  intro v e
  obtain ⟨p,rfl,_⟩ := wall_site e
  rw [pad_mem] at e ⊢
  omega

theorem census (z : ℤ) (n : ℕ) :
    (wall 2 z n).card = 6*(n+1) ∧ 44*n+18 ≤ volume (wall 2 z n) := by
  have h (w : ℤ) : (six w).card = 6 := by
    have c := six_shift 0 w
    rw [zero_add] at c
    rw [← c,shift,card_image_of_injective _ (add_right_injective _)]
    decide +kernel
  have i (w : ℤ) (m : ℕ) : six w ⊆ wall 2 w m := by
    cases m with
    | zero => exact Subset.refl _
    | succ k => exact subset_union_left
  induction n generalizing z with
  | zero => exact ⟨h z,le_of_eq (six_volume z).symm⟩
  | succ n ih =>
    have d : Disjoint (six z) (wall 2 (z+1) n) := by
      apply disjoint_left.mpr
      intro a b e
      obtain ⟨p,rfl,_⟩ := wall_site e
      have t := wall_mem.mp (i z 0 b)
      rw [wall_mem] at e
      omega
    have c := links_mono (Subset.refl (six z)) (i (z+1) n)
    rw [six_cross] at c
    change (six z ∪ wall 2 (z+1) n).card = _ ∧ _ ≤ volume (six z ∪ wall 2 (z+1) n)
    rw [card_union_of_disjoint d,volume_union d,h,six_volume]
    specialize ih (z+1)
    omega

theorem pad_size (z : ℤ) (n : ℕ) :
    (pad z n).card = 6*(n+2) ∧ 44*(n+1)+18 ≤ volume (pad z n) :=
  census _ _

end

end HP3D.Profile.Runs.Strip
