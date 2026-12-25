module

public import HP3D.DepthAdapted

/-! Horizontal pads have depth one at the new endpoints and depth two on the outside rails. Reserve a separate plane for each extended row. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Tiles.Pads

def port (w : ℕ) (x z : ℤ) (n : ℕ) (b : Bool) : Tip :=
  ⟨if b then x+n else x-1,1,z,Pads.boundary (w+2) b,by decide⟩

def lane (w : ℕ) (z : ℤ) : Set Cell := {v |
  -1 ≤ v 0 ∧ v 0 ≤ (w:ℤ)+2 ∧ 0 ≤ v 1 ∧ v 2=z}

variable {k w : ℕ} {r : Row k} {x z : ℤ} {b : Bool}

structure Room (w : ℕ) (x : ℤ) (r : Row k) : Prop where
  left : 1 ≤ x
  right : x+r.len ≤ (w:ℤ)+1

namespace Room
variable (h : Room w x r)
include h

theorem ends (z : ℤ) (b : Bool) :
    0 ≤ (port w x z r.len b).x ∧ (port w x z r.len b).x < ((w+2:ℕ):ℤ) ∧
    (port w x z r.len b).cost+r.len ≤ w+3 := by
  obtain ⟨l,t⟩ := h
  have := r.wide
  cases b <;> simp [port,Pads.boundary,Tip.cost,lengthX] <;> omega

theorem space (z : ℤ) (b : Bool) : (port w x z r.len b).space ⊆ lane w z := by
  intro v g
  obtain ⟨l,t⟩ := h
  have := Tip.bounds g
  cases b <;> simp [port,Pads.boundary,lane] at * <;> omega

theorem apart (z : ℤ) : Disjoint (port w x z r.len false).space (port w x z r.len true).space := by
  obtain ⟨l,t⟩ := h
  apply Set.disjoint_left.mpr
  intro v g e
  have a := Tip.bounds g
  have d := Tip.bounds e
  simp [port,Pads.boundary] at a d
  omega

theorem clear (z : ℤ) (b : Bool) : OpenAt (enlarged r x z) (port w x z r.len b) := by
  obtain ⟨l,t⟩ := h
  intro v g e
  have u := extent g
  have a := Tip.bounds e
  have := r.wide
  cases b <;> apply extCell <;> simp [port,Pads.boundary,Tip.start] at a ⊢ <;> omega

theorem chain {a b : Gaps} (d : k ≤ 20) (l : 20 ≤ a.length) (u : 20 ≤ b.length)
    {D : Finset Site} (m : r.sites x z ⊆ D) :
    Chain (a++r.word++b) (lane w z) (port w x z r.len false) (port w x z r.len true)
      (6+r.turns+6) (r.sites x z) D r.paid := by
  refine ⟨h.space z _,h.space z _,h.apart z,_,?_,
    (extended r x z d l u).mono (Set.Subset.refl _) le_rfl (Subset.refl _) m le_rfl,
    h.clear z _,h.clear z _⟩
  intro v e
  have := extent e
  obtain ⟨p,q⟩ := h
  unfold lane
  simp only [Set.mem_ofPred_eq]
  omega

end Room

end HP3D.Profile.Runs.Depth
