module

public import HP3D.SkewPad

/-! Select the outward diagonal on each rail according to the face and the direction of traversal. Consecutive rows then meet at adjacent rail tips. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Tiles.Pads

def anchor (w : ℕ) (r t : Bool) := 2*Pads.boundary w r - (t.toNat:ℤ)
def high (f d r : Bool) := if r=d then !f else f
def endAt {n : ℕ} (w : ℕ) (f : Bool) (i : Fin n) (r : Bool) :=
  anchor w r (high f (Sweep.dir n f i) r)

theorem edge_at (w : ℕ) (r t : Bool) :
    (anchor w r t+1)/2=Pads.boundary w r ∧
    anchor w r t /2=Pads.boundary w r-(t.toNat:ℤ) := by
  cases t <;> simp [anchor] <;> omega

variable {n w : ℕ} {f : Bool} {i j : Fin n}

def Pinned (w : ℕ) (f : Bool) (i : Fin n) (r : Bool) (t : Tip) : Prop :=
  t.x=Pads.boundary w r ∧ t.edge=t.x ∧ t.z=diagonal w f i -
    Pads.boundary w r + ((high f (Sweep.dir n f i) r).toNat:ℤ) ∧ t.cost ≤ 2

theorem pinned (r : Bool) {p : ℤ} (h : 0 ≤ p ∧ p ≤ 1) :
    Pinned w f i r (tip (diagonal w f i) (endAt w f i r) p h) := by
  refine ⟨(edge_at ..).1,rfl,?_,tip_cost⟩
  simp only [tip,endAt,(edge_at ..).2]
  omega

theorem Pinned.near {a b : Tip} (h : Pinned w f i (!(Sweep.dir n f i)) a)
    (g : Pinned w f j (Sweep.dir n f j) b) (e : j.val=i.val+1) : a.Close b := by
  obtain ⟨p,q,l,_⟩ := h
  obtain ⟨u,v,t,_⟩ := g
  have y : Sweep.dir n f j= !(Sweep.dir n f i) := by unfold Sweep.dir; rw [e,Sweep.step]
  left
  rw [q,p,v,u,l,t,y]
  refine ⟨rfl,?_⟩
  simp only [high,Bool.not_eq_self,ite_false,ite_true,diagonal,Depth.heightAt,Sweep.level,e]
  cases f <;> simp [Prism.sign] <;> omega

theorem Pinned.initial {a : Tip} (h : Pinned w f i (Sweep.dir n f i) a) (e : i.val=0) :
    (entry w f).Close a := by
  obtain ⟨p,q,l,_⟩ := h
  have y : Sweep.dir n f i= !f := by unfold Sweep.dir; rw [e]; rfl
  apply Pads.initial
  · rw [q,p,y]
  rw [l,y]
  cases f <;> simp [high,diagonal,Depth.heightAt,Sweep.level,Prism.sign,e,Pads.boundary]

end HP3D.Profile.Runs.Skew
