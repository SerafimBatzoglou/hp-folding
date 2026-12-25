module

public import HP3D.TubeHigh

/-! Closing cases one level below the opposite tip. Traverse the two remaining rails at the upper level, with a diagonal for the three-step case. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Tube
open Grid Lower FccHP

variable {x x' : ℤ}

theorem beside.ne (d : beside x x') : x ≠ x' := by unfold beside at d; omega

theorem sideways (d : beside x x') (y z : ℤ) : Step (pt x y z) (pt x' y z) := by
  rcases d with rfl|rfl
  · exact Face.across ..
  exact (Face.across ..).symm

theorem bridge3 {a b c d : Cell} (ab : Step a b) (bc : Step b c) (cd : Step c d)
    (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d) :
    Wire {a,b,c,d} a d 3 3 := by
  have w := Face.tack (Face.tack (Wire.edge cd (step_ne cd)) bc
    (by simp [step_ne bc,bd])) ab (by simp [step_ne ab,ac,ad])
  exact w

theorem fast (d : beside x x') (y : ℤ) :
    Wire (sky x x' ⟨y,true⟩ ⟨y+1,false⟩) (pt x y 0) (pt x' (y+1) (-2)) 3 3 := by
  have i : Step (pt x y 0) (pt x (y+1) (-1)) := by simp [step_delta]; decide
  have j : Step (pt x (y+1) (-1)) (pt x (y+1) (-2)) := by simp [step_delta]; decide
  have w := bridge3 i j (sideways d _ _) (by intro e; have := congrFun e 2; simp at this)
    (by intro e; exact d.ne (congrFun e 0)) (by intro e; exact d.ne (congrFun e 0))
  apply w.mono _ le_rfl
  rintro p (rfl|rfl|rfl|rfl)
  · exact .inl (start_free x ⟨y,true⟩)
  · left; simp [free]
  · left; simp [free]
  exact .inr (start_free x' ⟨y+1,false⟩)

theorem traverse (d : beside x x') (y : ℤ) (f : Bool) :
    Wire (sky x x' ⟨y,f⟩ ⟨y+1,!f⟩) (base x y f) (base x' (y+1) (!f)) 4 4 := by
  have i : Step (base x (y+1) f) (pt x (y+1) (-1)) := by
    cases f <;> simp [base,railZ,step_delta] <;> decide
  have j : Step (pt x (y+1) (-1)) (base x (y+1) (!f)) := by
    cases f <;> simp [base,railZ,step_delta] <;> decide
  have w := bridge3 i j (sideways d _ _)
    (by intro e; have := congrFun e 2; cases f <;> simp [base,railZ] at this)
    (by intro e; exact d.ne (congrFun e 0)) (by intro e; exact d.ne (congrFun e 0))
  have v := Face.tack w (Face.vertical x y _) (by
    rintro (e|e|e|e)
    all_goals have t := congrFun e 1; simp [base] at t)
  apply v.mono _ le_rfl
  rintro p (rfl|rfl|rfl|rfl|rfl)
  · exact .inl (start_free x ⟨y,f⟩)
  · left; cases f <;> simp [free,base,railZ]
  · left; simp [free]
  · left; cases f <;> simp [free,base,railZ]
  exact .inr (start_free x' ⟨y+1,!f⟩)

end Tube

end HP3D.Profile.Runs.Returns
