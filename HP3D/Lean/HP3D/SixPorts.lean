module

public import HP3D.SixCap

/-! The two spaces at the ends of a retained row. They are mutually disjoint, contained in the shell, and each touches its own row only at the corresponding terminal. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace Pads

def tip (w : ℕ) (x z : ℤ) (l : Line) (r : Bool) : Tip :=
  if r then ⟨x+l.len-1,l.final.last,z,w,l.final.normal.2.2⟩
  else ⟨x,l.first.first,z, -1,⟨l.first.normal.1,l.first.normal.2.1⟩⟩

structure Room (w : ℕ) (x : ℤ) (l : Line) : Prop where
  left : 0 ≤ x
  right : x+l.len ≤ w

variable {w n : ℕ} {x z : ℤ} {l : Line} {r f : Bool} {v : Cell}

theorem port_data (w : ℕ) (x z : ℤ) (l : Line) (r : Bool) :
    (tip w x z l r).edge=boundary w r ∧ (tip w x z l r).z=z := by
  cases r <;> exact ⟨rfl,rfl⟩

theorem endpoints (h : Room w x l) (r : Bool) (z : ℤ) :
    0 ≤ (tip w x z l r).x ∧ (tip w x z l r).x < w := by
  have := l.wide
  cases r <;> simp [tip] <;> obtain ⟨a,b⟩ := h <;> omega

theorem position (h : Room w x l) (a : v ∈ (tip w x z l r).space) :
    v 2=z ∧ 0 ≤ v 1 ∧ -1 ≤ v 0 ∧ v 0 ≤ w ∧
    (if r then x+l.len-1 ≤ v 0 else v 0 ≤ x) ∧
    (v 0 ≠ boundary w r → v 1=(tip w x z l r).y) := by
  have t := Tip.bounds a
  have := l.wide
  obtain ⟨u,b⟩ := h
  cases r <;> simp [tip,boundary] at t ⊢ <;> omega

theorem spaces (h : Room w x l) (z : ℤ) :
    Disjoint (tip w x z l false).space (tip w x z l true).space := by
  apply Set.disjoint_left.mpr
  intro v a b
  have d : v 0 ≤ x := (position h a).2.2.2.2.1
  have g : x+l.len-1 ≤ v 0 := (position h b).2.2.2.2.1
  have := l.wide
  omega

theorem limit (h : Room w x l) (u : 0 ≤ Prism.sign f z ∧ Prism.sign f z < n)
    (r : Bool) : (tip w x z l r).space ⊆ shell w n f := by
  intro v a
  obtain ⟨d,b,g,i,_⟩ := position h a
  exact ⟨g,i,b,by rw [d]; exact u⟩

theorem clear (h : Room w x l) (P : Line.Permission) (r : Bool) :
    OpenAt (Line.box P x z l) (tip w x z l r) := by
  intro v b a
  obtain ⟨g,k,_,_⟩ := Line.bounds b
  obtain ⟨t,_,_,_,d,y⟩ := position h a
  have y' := y (by cases r <;> simp [boundary] <;> obtain ⟨u,n⟩ := h <;> omega)
  refine extCell ?_ y' (t.trans (port_data ..).2.symm)
  cases r <;> simp [Tip.start,tip] at d ⊢ <;> omega

end Pads
end

end Tiles

end HP3D.Profile.Runs
