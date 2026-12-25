module

public import HP3D.TubeLadder

/-! After the short detour, a straight climb on the other extreme rail completes the triple. Consecutive triples alternate clean levels. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Tube
open Grid Lower FccHP

def shaft (x y z : ℤ) (n : ℕ) : Set Cell := {p | p 0=x ∧ p 2=z ∧ y ≤ p 1 ∧ p 1 ≤ y+n}

theorem upright (x y z : ℤ) (n : ℕ) :
    Wire (shaft x y z n) (pt x y z) (pt x (y+n) z) n 1 := by
  let v := ray (pt x y z) (pt 0 1 0)
  have a := rail (pt x y z) Face.vertical_dir
  refine ⟨v,⟨ray_zero ..,?_,?_,fun i _ => a.step i⟩,fun _ _ _ _ e => a.inj e,?_⟩
  · apply Face.coords <;> simp [v,ray]
  · intro i hi
    simp [shaft,v,ray,hi]
  exact steps_line _ _ _ (fun i _ => ray_step _ _ i)

def farPart (x y : ℤ) (f : Bool) (b : ℕ) :=
  insert (elbow x y f) (shaft x (y+shiftY f) (railZ (!f)) b)

theorem straight (x y : ℤ) (f : Bool) {a b : ℕ} (h : a ≤ b) :
    Wire (farPart x y f b) (elbow x y f) (tip x y f (rise f a b)) (b+1) 5 := by
  have d : Step (elbow x y f) (pt x (y+shiftY f) (railZ (!f))) := by
    cases f <;> simp [elbow,railZ,step_delta] <;> decide
  have v := Face.tack (upright x (y+shiftY f) (railZ (!f)) b) d
    (by cases f <;> simp [elbow,shaft,railZ])
  rw [show y+shiftY f+b = y+rise f a b by simp [rise,max_eq_right h]; ring,
    add_comm 1 b] at v
  exact v.mono (Set.Subset.refl _) (by decide)

theorem far_box {x y : ℤ} {f : Bool} {a b : ℕ} (h : a ≤ b) (k : 0 < a) :
    farPart x y f b ⊆ box x y f (rise f a b) := by
  rintro p (rfl|⟨l,r,u,v⟩)
  · cases f <;> simp [box,elbow,shiftY,rise,max_eq_right h]
    intros; omega
  have z : y+shiftY f+b = y+rise f a b := by simp [rise,max_eq_right h]; ring
  refine ⟨l,?_,?_,?_,v.trans z.le,?_,fun _ e => Face.coords _ _ _ _ l e r⟩
  all_goals cases f <;> simp [shiftY,railZ] at *
  all_goals intros; omega

theorem ordered (x y : ℤ) (f : Bool) {a b : ℕ} (k : 0 < a) (h : a ≤ b) :
    Triple x y f a b := by
  refine ⟨elbow x y f,.inl (adjacent ..),_,_,small x y f a k,straight x y f h,?_,
    Set.union_subset (near_box h) (far_box h k)⟩
  rintro p ⟨_,l,_⟩ (e|e)
  · exact e
  have r := e.2.1
  cases f <;> simp [railZ] at l r <;> omega

theorem triple (x y : ℤ) (f : Bool) {a b : ℕ} (u : 0 < a) (v : 0 < b) :
    Triple x y f a b := by
  rcases le_total a b with h|h
  · exact ordered _ _ _ u h
  exact (ordered _ _ _ v h).swap

end Tube

end HP3D.Profile.Runs.Returns
