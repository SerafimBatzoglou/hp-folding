module

public import HP3D.StripSlot

/-! Right joins increasing or decreasing by one. An increasing join uses the additional lower-level station before starting the equal-width route. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Bend
open Returns

variable {z : ℤ} {n : ℕ}

theorem rim (z : ℤ) : Step (pt 3 0 z) (pt 4 0 z) := by rw [step_delta]; simp; decide

theorem clear (z w : ℤ) : pt 3 0 z ∉ lane 4 64 w := by simp [lane]

theorem down (z : ℤ) (n : ℕ) :
    Span (room 3 2 z) (pt 3 0 z) (pt 2 0 (z+1))
      (pt 4 0 z) (pt 3 0 (z+1)) (n+1) 132 := by
  refine ⟨rim z,by rw [step_delta]; simp; decide,diff _ _ _,lower ..,upper ..,?_⟩
  have sub : lane 4 64 z ⊆ inside 3 2 z := outside (by decide) (by decide)
  cases n with
  | zero =>
    have t : Step (pt 4 0 z) (pt 3 0 (z+1)) := by rw [step_delta]; simp; decide
    exact (Wire.edge t (step_ne t)).mono (Set.insert_subset (sub (start ..))
      (Set.singleton_subset_iff.mpr (stagger z).1)) (by decide)
  | succ n =>
    have v := reach 4 64 z (k:=64) (by decide) (n:=n+1) (by omega)
    have r := Returns.Face.flip (Returns.Face.tack (Returns.Face.flip v)
      (rim (z+1)) (clear _ _))
    rw [show 1+(n+1)=n+1+1 by omega] at r
    exact r.mono (Set.insert_subset (stagger z).1 sub) le_rfl

theorem up (z : ℤ) (n : ℕ) :
    Span (room 2 3 z) (pt 2 0 z) (pt 3 0 (z+1))
      (pt 3 0 z) (pt 4 0 (if n=0 then z else z+1)) (n+1) 132 := by
  have sub : lane 4 64 z ⊆ inside 2 3 z := outside (by decide) (by decide)
  refine ⟨by rw [step_delta]; simp; decide,?_,diff _ _ _,lower ..,upper ..,?_⟩
  · split <;> rw [step_delta] <;> simp <;> decide
  cases n with
  | zero =>
    exact (Wire.edge (rim z) (step_ne (rim z))).mono
      (Set.insert_subset (stagger z).2 (Set.singleton_subset_iff.mpr (sub (start ..)))) (by decide)
  | succ n =>
    have v := reach 4 64 z (k:=64) (by decide) (n:=n+1) (by omega)
    have r := Returns.Face.tack v (rim z) (clear _ _)
    rw [show 1+(n+1)=n+1+1 by omega] at r
    exact r.mono (Set.insert_subset (stagger z).2 sub) le_rfl

theorem downOne (z : ℤ) :
    Span (room 3 2 z) (pt 3 0 z) (pt 2 0 (z+1))
      (pt 3 0 (z+1)) (pt 3 0 (z+1)) 0 132 :=
  Span.single (axis ..) (by rw [step_delta]; simp; decide) (diff _ _ _) (lower ..)
    (upper ..) (stagger z).1.1

theorem upOne (z : ℤ) :
    Span (room 2 3 z) (pt 2 0 z) (pt 3 0 (z+1))
      (pt 3 0 z) (pt 3 0 z) 0 132 :=
  Span.single (by rw [step_delta]; simp; decide) (axis ..) (diff _ _ _) (lower ..)
    (upper ..) (stagger z).2.1

end Bend

end HP3D.Profile.Runs.Strip
