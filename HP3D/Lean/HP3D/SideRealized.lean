module

public import HP3D.NearColumns

/-! Apply every selected local side rule simultaneously. Outside the bulk, select only changes with explicit physical witnesses. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Side
open Way Bond Revision Extension

open Assembly Relay Trade EvenRun Tier

def approved (q j : Event) (z : Scene) := j z ∧ Flank.Ready z.fits (layout q z) z.i

variable {q j : Event}

theorem physical (v : Suitable q) (j : Event) :
    certified (Extension.combined (splits q)) (approved q j) q := by
  intro s a n h
  let z : Scene := ⟨s,a,n,h,(0,0)⟩
  have u : ∀ i ∈ activeSet q h, Swap.Ready h i :=
    fun i g => v.feasible ⟨s,a,n,h,i⟩ (mem_filter.mp g).2
  have w : activeSet q h ⊆ Release.losses h := by
    intro i g
    exact mem_filter.mpr ⟨(mem_filter.mp g).1,.inr (v ⟨s,a,n,h,i⟩ (mem_filter.mp g).2).2.1⟩
  have e : ∀ i, Relay.restored s (roles q z) i ↔ splits q ⟨s,a,n,h,i⟩ :=
    fun i => split_iff q ⟨s,a,n,h,i⟩
  have d : ∀ i ∈ s.grid, Relay.restored s (roles q z) i → Release.removed h i :=
    fun i _ g => .inr ((e i).mp g).2.1
  have f : ∀ i ∈ activeSet (approved q j) h,
      Flank.Ready h (Flank.revised h (activeSet q h) (roles q z)) i :=
    fun i g => (mem_filter.mp g).2.2
  have y : Relay.joint h (Relay.restored s (roles q z)) =
      (fun i => Extension.combined (splits q) ⟨s,a,n,h,i⟩) := by
    funext i
    rw [Relay.joint,e]; rfl
  rw [← y]
  exact Flank.earns u w (scheduled q z v) d f

theorem realize_score (L : Limit) (v : Compatible q) (y : sound j)
    (t : ∀ᶠ z in bulk, j z → candidateAt q z)
    {f : Field} (u : Fixed f)
    (d : ∀ᶠ z in bulk, Extension.cost (Extension.combined Bypass.changed) z + f z ≤
      Extension.budget (Extension.combined Bypass.changed) (net j q) z) :
    7/2 + L.rate positive + Sample.neutral (EvenRun.price L.rate)/2 + mean L f/2 ≤ L.Q := by
  refine score _ _ L (physical v.suitable j) ?_ u ?_
  · filter_upwards [y] with z m a
    exact m a.1
  filter_upwards [realized q v,ready v.suitable,t,d] with z a b c e
  have h : approved q j z ↔ j z := ⟨And.left,fun g => ⟨g,b (c g)⟩⟩
  unfold Extension.cost Extension.budget savedCost Endcap.saving mask gate net sideNet
    flag restrict Extension.combined at *
  by_cases b' : Terminal.restored z ∨ Bypass.changed z <;> by_cases x : j z ∧ S z <;>
    simpa only [a,h,b',x,ite_true,ite_false] using e


end Side
end Scene
end
end HP3D.Profile
