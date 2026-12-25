module

public import HP3D.TubeBounds

/-! One overlapping triple with prescribed extreme rails. Its middle H touches at least one of the two others. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Tube
open Grid Lower FccHP

def railZ (f : Bool) : ℤ := if f then 0 else -2
def shiftY (f : Bool) : ℤ := if f then 1 else 0
def rise (f : Bool) (a b : ℕ) : ℤ := max a b + shiftY f
def base (x y : ℤ) (f : Bool) := pt x y (railZ f)
def tip (x y : ℤ) (f : Bool) (d : ℤ) := base x (y+d) (!f)
def elbow (x y : ℤ) (f : Bool) := pt x (y+shiftY f) (-1)

def box (x y : ℤ) (f : Bool) (d : ℤ) : Set Cell := {p |
  p 0 = x ∧ -2 ≤ p 2 ∧ p 2 ≤ 0 ∧ y ≤ p 1 ∧ p 1 ≤ y+d ∧
  (f = true → p 1 = y → p = base x y f) ∧
  (f = true → p 1 = y+d → p = tip x y f d)}

def Triple (x y : ℤ) (f : Bool) (a b : ℕ) :=
  let d := rise f a b
  ∃ m : Cell, (Step (base x y f) m ∨ Step m (tip x y f d)) ∧
    ∃ s t, Wire s (base x y f) m (a+1) 5 ∧ Wire t m (tip x y f d) (b+1) 5 ∧
      (∀ c ∈ s, c ∈ t → c = m) ∧ s ∪ t ⊆ box x y f d

theorem rise_symm (f : Bool) (a b : ℕ) : rise f a b = rise f b a := by
  simp [rise,max_comm]

theorem rise_pos (f : Bool) {a b : ℕ} (h : 0 < a) : 0 < rise f a b := by
  cases f <;> simp [rise,shiftY] <;> omega

def center (x y d : ℤ) := pt (2*x) (2*y+d) (-2)

theorem reflected (x y : ℤ) (f : Bool) (d : ℤ) :
    center x y d - base x y f = tip x y f d ∧ center x y d - tip x y f d = base x y f := by
  have a : center x y d - base x y f = tip x y f d := by
    unfold tip base
    apply Face.coords <;> cases f <;> simp [center,railZ] <;> omega
  exact ⟨a,by rw [← a,sub_sub_cancel]⟩

theorem box_flip {x y d : ℤ} {f : Bool} {p : Cell} (h : center x y d - p ∈ box x y f d) :
    p ∈ box x y f d := by
  have r := reflected x y f d
  simp only [box,Set.mem_ofPred] at h ⊢
  obtain ⟨a,b,c,e,g,t,u⟩ := h
  simp only [center,Pi.sub_apply,px,py,pz] at a b c e g
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · intro z i
    have v := u z (by simp [center,i]; ring)
    rw [← r.1] at v
    simpa using v
  intro z i
  have v := t z (by simp [center,i]; ring)
  rw [← r.2] at v
  simpa using v

theorem Triple.swap {x y : ℤ} {f : Bool} {a b : ℕ} (h : Triple x y f a b) :
    Triple x y f b a := by
  simp only [Triple,rise_symm f b a] at h ⊢
  obtain ⟨m,c,s,t,l,r,u,v⟩ := h
  let d := center x y (rise f a b)
  have z := reflected x y f (rise f a b)
  have c' := c.elim (fun q => Or.inr (reflect_step d q).symm)
    (fun q => Or.inl (reflect_step d q).symm)
  have l' := Face.flip (reflect l d)
  have r' := Face.flip (reflect r d)
  simp only [d,z.1,z.2] at c' l' r'
  refine ⟨_,c',_,_,r',l',?_,?_⟩
  · intro p g k
    have e := u (d-p) k g
    rw [← e,sub_sub_cancel]
  intro p e
  exact box_flip (v (Or.symm e))

end Tube

end HP3D.Profile.Runs.Returns
