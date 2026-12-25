module

public import HP3D.TubeTriple

/-! The short gap is realized by the parallel ladder. The height estimate is forced by the distances from its two endpoints. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Tube
open Grid Lower FccHP

def nearPart (x y : ℤ) (f : Bool) (a : ℕ) := {p : Cell |
  p 0 = x ∧ (p 2 = railZ f ∨ p 2 = -1) ∧ y ≤ p 1 ∧ p 1 ≤ y+a ∧
  (f = true → p 1 = y → p = base x y f) ∧
  (p 2 = -1 → p 1 = y+shiftY f → p = elbow x y f)}

theorem adjacent (x y : ℤ) (f : Bool) : Step (base x y f) (elbow x y f) := by
  cases f <;> simp [base,elbow,shiftY,railZ,step_delta] <;> decide

theorem rungs (x y : ℤ) (f : Bool) :
    Both (base x y f) (elbow x y f)
      (zone (base x y f) (elbow x y f)
        (base x y f+pt 0 1 0) (elbow x y f+pt 0 1 0) (pt 0 1 0)) := by
  apply parallel (adjacent x y f) Face.vertical_dir _ 2 _ rfl
  · left
    cases f <;> simp [base,elbow,shiftY,railZ,step_delta] <;> decide
  cases f <;> simp [base,elbow,railZ]

theorem small (x y : ℤ) (f : Bool) (a : ℕ) (h : 0 < a) :
    Wire (nearPart x y f a) (base x y f) (elbow x y f) (a+1) 5 := by
  have e := Face.wiring (rungs x y f).1 (show 0 < a+1 by omega)
  apply (cap e (y+a) (by cases f <;> simp [base,elbow,shiftY] <;> omega)).mono _ le_rfl
  rintro p ⟨v,m⟩
  change p 1 ≤ y+a at m
  have t : p 0=x ∧ (p 2 = railZ f ∨ p 2 = -1) ∧ y ≤ p 1 ∧
      (f = true → p 1 = y → p = base x y f) := by
    rcases v with rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
    · simp [base]
    · cases f <;> simp [elbow,shiftY]
    · simp [base,ray]; omega
    cases f <;> simp [elbow,shiftY,ray] <;> omega
  exact ⟨t.1,t.2.1,t.2.2.1,m,t.2.2.2,fun u v => Face.coords _ _ _ _ t.1 v u⟩

theorem near_box {x y : ℤ} {f : Bool} {a b : ℕ} (h : a ≤ b) :
    nearPart x y f a ⊆ box x y f (rise f a b) := by
  rintro p ⟨r,l,u,v,c,_⟩
  refine ⟨r,?_,?_,u,?_,c,?_⟩
  all_goals cases f <;> simp [railZ,rise,shiftY] at *
  all_goals omega

end Tube

end HP3D.Profile.Runs.Returns
