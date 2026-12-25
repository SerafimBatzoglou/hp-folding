module

public import HP3D.ReturnStock

/-! Connect the geometric payment to the actual reservation and cash value of a finite shift assignment. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Join
open Grid Lower FccHP LocalPath

variable {ι β : Type} {j : Join ι β} {a : ι → β} {x z : ℤ} {free : ℤ → ℤ → Prop}

def Extras (j : Join ι β) (a : ι → β) (x z : ℤ) (free : ℤ → ℤ → Prop) :=
  ((j.before a).extra (a ((j.before a).row 0)) = true → free (x+2) (z-1)) ∧
  ((j.after a).extra (a ((j.after a).row 0)) = true → free (x+extraX j.k) (z+1))

theorem tested (g : j.Accurate a x z free) (e : j.Extras a x z free) {u t : ℤ}
    (p : Tested j.k (j.left a) (j.right a) u t) : free (x+u) (z+t) := by
  rcases p with ⟨h,l,r,n⟩|⟨rfl,rfl,w⟩|⟨rfl,rfl,w⟩
  · have d := guarded g (x+u) (show x+u=x ∨ x+u=x+1 by omega)
    change ¬free _ _ ∧ ∀ v, z-((j.left a).1:ℤ) ≤ v → v ≤ z+((j.right a).1:ℤ) →
      v ≠ z → free (x+u) v at d
    exact d.2 _ (by omega) (by omega) (by omega)
  · rw [← sub_eq_add_neg]
    exact e.1 (((j.before a).observe_ok a 7).2.2 w).1
  exact e.2 (((j.after a).observe_ok a 5).2.2 w).1

def Eligible (free : ℤ → ℤ → Prop) (x z : ℤ) (D : Finset Site) :=
  ∀ d ∈ D, ∃ u v t : ℤ, free (x+u) (z+t) ∧ 0 ≤ v ∧ v ≤ 2 ∧ d = site (pt u v t)

theorem physical (g : j.Accurate a x z free) (e : j.Extras a x z free)
    {w : Gaps} {p q : ℤ} (h : LocalPath.Ready w p q j.k j.plus j.hh) :
    let r := (j.reserve a x z).route
    ∃ (D : Finset Site) (u : ℕ), Eligible free x z D ∧ (u:ℝ) = j.cash a ∧
      Delivery w (Face.Allowed p q r.backwardReach r.forwardReach)
        (pt 0 p 0) (pt 1 q 0) D (30+10*j.k) u := by
  let r := (j.reserve a x z).route
  have ok : Route.allowed j.k j.plus (j.left a) (j.right a) r := (j.reserve a x z).ok
  refine ⟨stock j.k (j.left a) (j.right a) r,_,?_,j.amount a x z,h _ _ r ok⟩
  intro d hd
  obtain ⟨u,v,t,c,l,b,s⟩ := coverage ok _ hd
  exact ⟨u,v,t,tested g e c,l,b,s⟩

end Join

end HP3D.Profile.Runs.Returns
