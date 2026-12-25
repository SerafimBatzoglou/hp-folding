module

public import HP3D.StripBend

/-! Specify the two reserved portions of a bridge. Their only overlap with the adjacent moves will be the two endpoints. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Bend

def endX (x : ℤ) : ℤ := if x=0 then -64 else 64

def slot (x z : ℤ) := {p : Cell | p 2=z ∧
    min x (endX x) ≤ p 0 ∧ p 0 ≤ max x (endX x) ∧
    p 1 ≤ 0 ∧ (p 1=0 ∨ p 0=endX x)}

def room (x y z : ℤ) := slot x z ∪ slot y (z+1)

def allowed (x y : ℤ) := (x=0 ∧ y=0) ∨ (2 ≤ x ∧ x ≤ 3 ∧ 2 ≤ y ∧ y ≤ 3)

def inside (x y z : ℤ) :=
  {v | v ∈ room x y z ∧ v≠pt x 0 z ∧ v≠pt y 0 (z+1)}

variable {x y z : ℤ}

theorem endpoint (x z : ℤ) : pt x 0 z ∈ slot x z := by simp [slot]

theorem lower (x y z : ℤ) : pt x 0 z ∈ room x y z := .inl (endpoint ..)
theorem upper (x y z : ℤ) : pt y 0 (z+1) ∈ room x y z := .inr (endpoint ..)
theorem diff (x y z : ℤ) : pt x 0 z ≠ pt y 0 (z+1) := by
  intro h
  have := congrFun h 2
  simp at this

theorem same (x z : ℤ) : lane x (endX x) z = room x x z := by
  ext v
  simp only [lane,room,Set.mem_union,slot,Set.mem_ofPred_eq]
  tauto

theorem outside (h : 2 ≤ x ∧ x ≤ 3) (g : 2 ≤ y ∧ y ≤ 3) :
    lane 4 64 z ⊆ inside x y z := by
  intro v e
  simp only [lane,Set.mem_ofPred_eq] at e
  refine ⟨?_,fun u => ?_,fun u => ?_⟩
  · simp only [room,Set.mem_union,slot,Set.mem_ofPred_eq,endX,
      show x≠0 by omega,show y≠0 by omega,ite_false]
    omega
  · subst v; rw [px] at e; omega
  subst v; rw [px] at e; omega

theorem stagger (z : ℤ) :
    pt 3 0 (z+1) ∈ inside 3 2 z ∧ pt 3 0 z ∈ inside 2 3 z := by
  refine ⟨⟨.inr ?_,(diff 3 3 z).symm,?_⟩,⟨.inl ?_,?_,diff 3 3 z⟩⟩
  · simp [slot,endX]
  · intro e; have := congrFun e 0; simp at this
  · simp [slot,endX]
  intro e; have := congrFun e 0; simp at this

end Bend

end HP3D.Profile.Runs.Strip
