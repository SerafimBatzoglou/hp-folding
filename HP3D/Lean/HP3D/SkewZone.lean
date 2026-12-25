module

public import HP3D.SkewExit

/-! A symmetric range of third coordinates for the tilted slab. The final point of each face will bracket that entire range. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Tiles.Pads
variable {w n : ℕ} {f r : Bool} {u : Cell} {p q : Tip} {m : ℕ}

def radius (w n : ℕ) := w+2*n+3

def shell (w n : ℕ) := {v : Cell | -1 ≤ v 0 ∧ v 0 ≤ w ∧ 0 ≤ v 1 ∧
  -((radius w n:ℕ):ℤ) ≤ v 2 ∧ v 2 ≤ radius w n}

theorem rooms_bound (w n : ℕ) (f : Bool) :
    rooms w f (univ : Finset (Fin n)) ⊆ shell w n := by
  rintro v ⟨i,_,h⟩
  cases f <;> simp [room,inside,diagonal,Depth.heightAt,Sweep.level,Prism.sign,
    shell,radius] at h ⊢ <;> omega

theorem apart_entry (w n : ℕ) (f : Bool) : Disjoint (entry w f).space (shell w n) := by
  apply Set.disjoint_left.mpr
  intro v h e
  have := entry_ray h
  cases f <;> simp [Pads.outside,shell] at this e <;> omega

theorem tip_start (q : Tip) : q.start ∈ q.space := by
  left
  simp [Tip.start,segmentX]

theorem tip_height (h : q.space ⊆ shell w n) :
    -((radius w n:ℕ):ℤ) ≤ q.z ∧ q.z ≤ radius w n := (h (tip_start q)).2.2.2

def zone (K : ℕ) (f : Bool) (h : ℤ) : Set Cell := {p |
  (if f then 1 ≤ p 1 else p 1 ≤ 0) ∧
  (if f then h ≤ p 2 ∧ p 2 ≤ K else -(K:ℤ) ≤ p 2 ∧ p 2 ≤ -h) ∧
  (p ∈ Pads.seam → p=root f)}

theorem in_zone {h : ℤ} (r : safe w f u) (a : h ≤ u 2) (b : u 2 ≤ (n:ℤ)) :
    (Prism.place w f).pos u ∈ zone n f h := by
  cases f <;> simp only [zone,Set.mem_ofPred_eq,Prism.place,Frame.pos,root,
    Bool.false_eq_true,ite_false,ite_true,Pi.sub_apply,Pi.add_apply,px,py,pz,Pads.seam,safe] at * <;>
    refine ⟨by omega,by omega,fun e => ?_⟩ <;> apply extCell <;> simp <;> omega

def Half (K : ℕ) (f : Bool) (a : Gaps) (k : ℕ) (A : Finset Site) :=
  ∃ (h : ℤ) (z : Cell), h ≤ -(K:ℤ) ∧
    z 2 = Prism.sign f h ∧ Built a (zone K f h) (root f) z k A A 0

end HP3D.Profile.Runs.Skew
