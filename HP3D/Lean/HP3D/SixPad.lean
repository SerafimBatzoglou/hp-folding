module

public import HP3D.SixAxis

/-! A pad from an actual row endpoint extends horizontally to the exterior and rises there to depth two. It leaves the rest of the outward ray free. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace Pads

structure Tip where
  x : ℤ
  y : ℤ
  z : ℤ
  edge : ℤ
  normal : 0 ≤ y ∧ y ≤ 2

namespace Tip

def start (p : Tip) := pt p.x p.y p.z
def finish (p : Tip) := pt p.edge 2 p.z

def space (p : Tip) := segmentX p.x p.edge p.y p.z ∪ Face.top p.edge p.y p.z
def foot (p : Tip) := segmentX p.x p.edge p.y p.z ∪ post p.edge p.y p.z
def cost (p : Tip) := lengthX p.x p.edge + (2-p.y).toNat

variable {p q : Tip} {v : Cell}

theorem walk (p : Tip) : Wire p.foot p.start p.finish p.cost 2 := by
  apply (horizontal p.x p.edge p.y p.z).append (rise _ _ _ p.normal.2)
  intro u a b
  exact extCell b.1 a.2.2.1 b.2.2.2

theorem subset (p : Tip) : p.foot ⊆ p.space := by
  rintro v (h|h)
  · exact .inl h
  exact .inr ⟨h.1,h.2.1,h.2.2.2⟩

theorem top (p : Tip) : Face.top p.edge 2 p.z ⊆ p.space :=
  fun _ h => .inr ⟨h.1,p.normal.2.trans h.2.1,h.2.2⟩

theorem bounds (a : v ∈ p.space) :
    v 2=p.z ∧ min p.x p.edge ≤ v 0 ∧ v 0 ≤ max p.x p.edge ∧
      0 ≤ v 1 ∧ (v 0≠p.edge → v 1=p.y) := by
  have := p.normal
  simp only [space,segmentX,Face.top,Set.mem_union,Set.mem_ofPred_eq] at a
  omega

theorem joint (a : v ∈ p.foot) (b : v ∈ Face.top p.edge 2 p.z) : v=p.finish := by
  have := p.normal
  simp only [foot,segmentX,post,Face.top,Set.mem_union,Set.mem_ofPred_eq] at a b
  apply extCell <;> simp only [finish,px,py,pz] <;> omega

theorem separate (e : p.z≠q.z) (a : v ∈ p.space) (b : v ∈ q.space) : False :=
  e ((bounds a).1.symm.trans (bounds b).1)

end Tip

end Pads
end

end Tiles

end HP3D.Profile.Runs
