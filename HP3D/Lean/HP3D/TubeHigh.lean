module

public import HP3D.TubePlan

/-! Close at equal heights. On different rails the connector uses three fixed steps and a ladder strictly above the common level. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Tube
open Grid Lower FccHP

def beside (x x' : ℤ) := x' = x+1 ∨ x = x'+1

def free (x : ℤ) (u : Level) : Set Cell := {p |
  p 0=x ∧ -2 ≤ p 2 ∧ p 2 ≤ 0 ∧ u.y ≤ p 1 ∧ (p 1 = u.y → p = u.atX x)}

def sky (x x' : ℤ) (u v : Level) := free x u ∪ free x' v

variable {x x' : ℤ}

theorem start_free (x : ℤ) (u : Level) : u.atX x ∈ free x u := by
  cases h : u.f <;> simp [Level.atX,free,base,railZ,h]

theorem ladder (d : beside x x') (y z : ℤ) (m : ℕ) (a : 0 < m) :
    Wire (Face.roof x x' y y z) (pt x y z) (pt x' y z) m 5 := by
  rcases d with rfl|rfl
  · exact Face.wiring (Face.across_rails x y z).1 a
  rw [Face.roof,Set.union_comm]
  exact Face.wiring (Face.across_rails x' y z).2 a

theorem same (d : beside x x') (u : Level) (m : ℕ) (a : 0 < m) :
    Wire (sky x x' u u) (u.atX x) (u.atX x') m 5 := by
  apply (ladder d u.y (railZ u.f) m a).mono _ le_rfl
  have h : -2 ≤ railZ u.f ∧ railZ u.f ≤ 0 := by cases u.f <;> decide
  have e (j : ℤ) : Face.top j u.y (railZ u.f) ⊆ free j u := by
    rintro p ⟨l,t,r⟩
    exact ⟨l,r.symm ▸ h.1,r.symm ▸ h.2,t,fun a => Face.coords _ _ _ _ l a r⟩
  exact Set.union_subset_union (e _) (e _)

theorem high (d : beside x x') (y : ℤ) (m : ℕ) (a : 4 ≤ m) :
    Wire (sky x x' ⟨y,true⟩ ⟨y,false⟩) (pt x y 0) (pt x' y (-2)) m 8 := by
  have i : Step (pt x y 0) (pt x (y+1) (-1)) := by simp [step_delta]; decide
  have j : Step (pt x' (y+1) (-2)) (pt x' (y+1) (-1)) := by simp [step_delta]; decide
  have l := ladder d (y+1) (-1) (m-3) (by omega)
  have u := Face.tack l i (by simp [Face.roof,Face.top])
  have v := Face.tack (Face.flip u) j (by simp [Face.roof,Face.top]; intro e; have := congrFun e 2; simp at this)
  have w := Face.flip (Face.tack v (Face.vertical x' y (-2)) (by
    simp [Face.roof,Face.top]
    constructor
    · intro e; have := congrFun e 1; simp at this
    intro e; have := congrFun e 2; simp at this))
  rw [show 1+(1+(1+(m-3)))=m by omega] at w
  apply w.mono _ (by decide)
  rintro p (rfl|rfl|rfl|e|e)
  · exact .inr (start_free x' ⟨y,false⟩)
  · right; simp [free]
  · exact .inl (start_free x ⟨y,true⟩)
  · left; simp [free]; simp [Face.top] at e; omega
  right; simp [free]; simp [Face.top] at e; omega

end Tube

end HP3D.Profile.Runs.Returns
