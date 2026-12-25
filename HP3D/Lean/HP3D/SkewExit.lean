module

public import HP3D.SkewStack

/-! Take one step beyond the last rail before rising. The descent is three columns outside that rail. The entrance ray cannot intersect either part. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Tiles.Pads
variable {w n : ℕ} {f r : Bool} {u : Cell} {p q : Tip} {m : ℕ}

def spur (q : Tip) (r : Bool) : Tip :=
  ⟨q.x,q.y,q.z,if r then q.x+1 else q.x-1,q.normal⟩

theorem side (q : Tip) (r : Bool) : (spur q r).side r := by
  cases r <;> simp [Tip.side,spur]

theorem spur_cost (q : Tip) (r : Bool) : (spur q r).cost ≤ 3 := by
  have := q.normal
  cases r <;> simp [spur,Tip.cost,lengthX] <;> omega

theorem free {i : Fin n} (e : Pinned w f i (!(Sweep.dir n f i)) q)
    (h : (!(Sweep.dir n f i))=(!f)) : q.z≠0 := by
  have y := e.2.2.1
  simp only [high,Bool.not_eq_self,ite_false] at y
  rw [h] at y
  cases f <;> simp [diagonal,Depth.heightAt,Sweep.level,Prism.sign,Pads.boundary] at y <;> omega

theorem escape (x : q.x=Pads.boundary w r) (h : u ∈ (spur q r).exitSet r m)
    (l : -1 ≤ u 0) (d : u 0 ≤ w) : u=q.start := by
  have := q.normal
  cases r <;> apply extCell <;>
    simp only [Tip.exitSet,Tip.outward,spur,Tip.space,segmentX,Returns.Face.top,
      Pads.below,Tip.start,px,py,pz,Set.mem_union,Set.mem_ofPred_eq,Pads.boundary,
      Bool.false_eq_true,ite_true,ite_false] at x h ⊢ <;> omega

theorem avoid (x : q.x=Pads.boundary w r) (z : r=(!f) → q.z≠0)
    (h : u ∈ (spur q r).exitSet r m) (g : u ∈ (entry w f).space) : False := by
  have t := entry_ray g
  cases r <;> cases f <;>
    simp [Tip.exitSet,Tip.outward,spur,Tip.space,segmentX,Returns.Face.top,
      Pads.below,Pads.boundary,Pads.outside] at x h t z <;> omega

theorem exit_bounds (x : q.x=Pads.boundary w r) (h : u ∈ (spur q r).exitSet r m) :
    safe w f u ∧ q.z-m ≤ u 2 ∧ u 2 ≤ q.z := by
  have := q.normal
  cases r <;> cases f <;>
    simp [Tip.exitSet,Tip.outward,spur,Tip.space,segmentX,Returns.Face.top,
      Pads.below,Pads.boundary,safe] at x h ⊢ <;> omega

end HP3D.Profile.Runs.Skew
