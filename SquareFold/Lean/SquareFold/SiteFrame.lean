module

public import SquareFold.SiteOrdinary

/-! The index sets in their two inward readings have the same
parity. In common coordinates they have opposite parity. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP SquareFold.Units

def carrier (s t : Finset ℤ) := s ∪ reflect (-1) t

structure Frame (s t : Finset ℤ) (n : ℤ) (P : ℤ → Prop) : Prop where
  hit : ∀ i ∈ carrier s t, P i
  shift : ∀ i, P (i+n) ↔ P i
  color : ∀ i ∈ s ∪ t, ∀ j ∈ s ∪ t, (i-j)%2=0
  spread : ∀ i ∈ carrier s t, ∀ j ∈ carrier s t, i-j ≤ n-5
  even : n%2=0
  pos : 0 < n

variable {s t : Finset ℤ} {n a c : ℤ} {P : ℤ → Prop}

theorem carrier_iff : a ∈ carrier s t ↔ a ∈ s ∨ -1-a ∈ t := by
  rw [carrier,Finset.mem_union,reflected]

theorem other_iff : -1-a ∈ carrier s t ↔ a ∈ carrier t s := by
  rw [carrier_iff,carrier_iff,show -1-(-1-a)=a by omega,or_comm]

namespace Frame

theorem back (h : Frame s t n P) (u : ℤ) : P (u-n) ↔ P u := by
  have q := h.shift (u-n)
  rwa [sub_add_cancel,iff_comm] at q

theorem swap (h : Frame s t n P) : Frame t s n (fun i => P (-1-i)) where
  hit _ m := h.hit _ (other_iff.mpr m)
  shift i := by rw [show -1-(i+n)= -1-i-n by omega]; exact h.back _
  color := by rw [Finset.union_comm]; exact h.color
  spread i a j b := by
    have := h.spread _ (other_iff.mpr b) _ (other_iff.mpr a)
    omega
  even := h.even
  pos := h.pos

theorem same (h : Frame s t n P) (i : a ∈ s) (j : c ∈ s) : (a-c)%2=0 :=
  h.color _ (Finset.mem_union_left _ i) _ (Finset.mem_union_left _ j)

theorem opposite (h : Frame s t n P) (i : a ∈ s) (j : c ∈ t) : gap a c%2=1 := by
  have := h.color _ (Finset.mem_union_left _ i) _ (Finset.mem_union_right _ j)
  unfold gap
  omega

theorem cover (h : Frame s t n P) (i : a ∈ s) : P a :=
  h.hit a (carrier_iff.mpr (Or.inl i))

theorem width (h : Frame s t n P) (i : a ∈ s) (j : c ∈ s) : a-c ≤ n-5 :=
  h.spread a (carrier_iff.mpr (Or.inl i)) c (carrier_iff.mpr (Or.inl j))

theorem apart (h : Frame s t n P) : Disjoint (heads s) (reflect (-1) (heads t)) := by
  rw [Finset.disjoint_left]
  intro x i j
  have := h.opposite (head_mem i) (head_mem (reflected.mp j))
  unfold gap at this
  omega

theorem marks_hit (h : Frame s t n P) (m : a ∈ marks s t) : P (a-1) := by
  apply h.hit _ (carrier_iff.mpr (Or.inr ?_))
  rw [show -1-(a-1)= -a by omega]
  exact (Finset.mem_filter.mp m).2

theorem at_head (h : Frame s t n P) (m : a ∈ heads s) : Head s t a a P where
  head := m
  start := h.cover (head_mem m)
  mate p := h.cover (finish p)
  front := h.marks_hit
  back v := by simpa only [show a+2-1=a+1 by omega] using h.marks_hit v

end Frame
end SquareFold.Sites
