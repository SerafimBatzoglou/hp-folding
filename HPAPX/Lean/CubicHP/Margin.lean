module

public import CubicHP.Neighbors
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Sqrt

/-! Count exposed rails through missing tiles in the enlarged square.
    No assumption on the distribution of the holes is needed. -/
@[expose] public section
namespace CubicHP.Build
abbrev Index := ℕ × ℕ

def square (n : ℕ) := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
def enlarged (n : ℕ) := Finset.range (n+2) ×ˢ Finset.range (n+2)
def lanes (n : ℕ) (s : Finset Index) := s.biUnion fun p => (tile (center n p)).toFinset
def rim (n : ℕ) (s : Finset Index) :=
  (lanes n s).filter fun a => ∃ t ∈ steps, a+t ∉ lanes n s

variable {n : ℕ} {s : Finset Index} {a : Rail} {p : Index}

theorem in_square : p ∈ square n ↔ (1 ≤ p.1 ∧ p.1 ≤ n) ∧ (1 ≤ p.2 ∧ p.2 ≤ n) := by
  simp only [square,Finset.mem_product,Finset.mem_Icc]

theorem in_lanes : a ∈ lanes n s ↔ ∃ p ∈ s, a ∈ tile (center n p) := by
  simp only [lanes,Finset.mem_biUnion,List.mem_toFinset]

theorem lanes_card (n : ℕ) (s : Finset Index) : (lanes n s).card ≤ s.card * 8 := by
  apply Finset.card_biUnion_le_card_mul
  intro p _
  exact (List.toFinset_card_le _).trans (by simp [tile,offsets])

theorem square_sub (n : ℕ) : square n ⊆ enlarged n := by
  intro p h
  have := in_square.mp h
  simp only [enlarged,Finset.mem_product,Finset.mem_range]
  omega

theorem rim_bound (sub : s ⊆ square n) :
    (rim n s).card ≤ ((n+2)*(n+2)-s.card)*32 := by
  let missed := lanes n (enlarged n \ s)
  have cover : rim n s ⊆ missed.biUnion (fun c => steps.image (c - ·)) := by
    intro x h
    obtain ⟨m,t,unit,out⟩ := Finset.mem_filter.mp h
    obtain ⟨p,hp,cell⟩ := in_lanes.mp m
    obtain ⟨i,j⟩ := in_square.mp (sub hp)
    obtain ⟨q,u,v,w⟩ := neighbor (c := x+t) i j cell
      (at_step.mpr (by simpa only [add_sub_cancel_left] using unit))
    have vacant : q ∉ s := fun e => out (in_lanes.mpr ⟨q,e,w⟩)
    have outside : q ∈ enlarged n := Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr u,Finset.mem_range.mpr v⟩
    exact Finset.mem_biUnion.mpr ⟨x+t,in_lanes.mpr
      ⟨q,Finset.mem_sdiff.mpr ⟨outside,vacant⟩,w⟩,
      Finset.mem_image.mpr ⟨t,unit,add_sub_cancel_right _ _⟩⟩
  have upper := Finset.card_biUnion_le_card_mul missed (fun c => steps.image (c - ·)) 4
    (fun _ _ => Finset.card_image_le.trans (by decide))
  have small := lanes_card n (enlarged n \ s)
  rw [Finset.card_sdiff_of_subset (Finset.Subset.trans sub (square_sub n)),enlarged,
    Finset.card_product,Finset.card_range] at small
  refine ((Finset.card_le_card cover).trans upper).trans ?_
  exact (Nat.mul_le_mul_right 4 small).trans (le_of_eq (Nat.mul_assoc _ 8 4))

end CubicHP.Build
