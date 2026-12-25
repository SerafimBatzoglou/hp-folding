module
public import TriAPX.InlayTrace

/-! Placement of disk words by translation or half-turn, independently
of the direction of reading. -/
@[expose] public section
namespace TriAPX.DiskLabels.Catalog
open Finset
variable {D : DiskLabels} {C : Catalog D}

structure Placement (C : Catalog D) where
  offset : C.Id → ℤ
  left : ∀ x, 0 ≤ offset x
  right : ∀ x, offset x+D.width ≤ C.radius x.1 x.2
  up : C.Id → Bool
  origin : C.Id → Site

namespace Placement
variable (Z : Placement C) (x : C.Id) (rev : Bool)

def move (z : Site) := if Z.up x then Z.origin x-z else z+Z.origin x

theorem unique : Function.Injective (Z.move x) := by
  intro a b t
  unfold move at t
  split at t
  · exact sub_right_inj.mp t
  exact add_right_cancel t

theorem step (a b : Site) (h : Adj a b) : Adj (Z.move x a) (Z.move x b) := by
  unfold move
  split
  · rw [Adj,sub_sub_sub_cancel_left]
    exact h.symm
  rw [Adj,add_sub_add_right_eq_sub]
  exact h

def unit := D.unit x.1 x.2.val (C.radius x.1 x.2) (Z.offset x) (Z.left x) (Z.right x)

def path := ((Z.unit x).slide.facing rev).placed (Z.move x) (Z.unique x) (Z.step x)

def traces : ((C.text x).facing rev).Traces (Z.path x rev) univ :=
  ((D.displaced x.1 x.2.val (C.large x.1 x.2) (Z.left x) (Z.right x)).facing rev).placed
    (Z.move x) (Z.unique x) (Z.step x)

theorem length : (Z.path x rev).len = (C.text x).s := by
  rw [← (Z.traces x rev).length,Triples.facing_size]

theorem visits (z : Site) : (Z.path x rev).visits z ↔
    ∃ u, (Z.unit x).slide.visits u ∧ Z.move x u = z := by
  have h : (Z.path x rev).visits z ↔
      ∃ u, ((Z.unit x).slide.facing rev).visits u ∧ Z.move x u = z := by
    constructor
    · rintro ⟨i,l,r,e⟩
      exact ⟨_,⟨i,l,r,rfl⟩,e⟩
    rintro ⟨u,⟨i,l,r,rfl⟩,e⟩
    exact ⟨i,l,r,e⟩
  rw [h]
  cases rev
  · rfl
  simp only [Route.facing,ite_true,Route.reverse_visits]

end Placement
end TriAPX.DiskLabels.Catalog
