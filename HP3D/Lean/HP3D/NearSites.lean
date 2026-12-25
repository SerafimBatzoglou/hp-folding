module

public import HP3D.NearOwner

/-! The three retained neighbors, including the station one row farther than the new H. -/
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

def slots (z : Scene) := ¬M (above z) ∧ clear (above (above z)) ∧
  (¬M (next (above z)) ∨ T (next (above z))) ∧ clear (above (next (above z)))

theorem down_up : ∀ᶠ z in bulk, low (above z) = z := by
  filter_upwards [below.inverse.undo] with z h
  rw [Move.inv_inv] at h; exact h

theorem up_addr : ∀ᶠ z in bulk,
    color (above z).i.1 = color z.i.1 ∧ addr (above z) = addr z+(0,-1) := by
  filter_upwards [below.inverse.via low_addr,down_up] with z h d
  change color (low (above z)).i.1 = color (above z).i.1 ∧
    addr (low (above z)) = addr (above z)+(0,1) at h
  rw [d] at h
  exact ⟨h.1.symm,by rw [h.2,add_assoc,show ((0,1):Pos)+(0,-1) = 0 by decide,add_zero]⟩

theorem place : ∀ᶠ z in bulk, Flank.Place z.s z.i := by
  filter_upwards [interior,below.inverse.via interior,below.inverse.via below_eq,
    down_up,far below.inverse.radius] with z a b e d f
  obtain ⟨u,t,_⟩ := below.inverse.info f
  refine ⟨a,b,e.symm.trans (congrArg Scene.i d),u,?_⟩
  rw [Flank.near,t,Move.heightAt]
  rcases face z.i.1 with u|u <;> simp [below,Move.inverse,axis,Lower.side,u]

theorem retained_at : ∀ᶠ z in bulk, Slide.old (next z).i = retained z.i ∧
    Slide.old (above (next z)).i = upper z.i := by
  filter_upwards [ahead_eq,ahead.via place] with z e a
  have u : (Flank.near (ahead.go z).i).2 = (ahead.go z).i.2 := by have h := congrArg Prod.snd a.back; exact h
  constructor
  · simp only [Slide.old,next,Move.go,station,e.1,e.2,retained]
  change Slide.old (Flank.near (ahead.go z).i) = _
  rw [Slide.old,station,u,a.face,a.height]
  simp only [Move.go,e.1,e.2,upper]

theorem not_hole : ∀ᶠ z in bulk, ¬D z → Slide.old z.i ∉ Release.holes z.fits := by
  filter_upwards [lost_iff,erased_miss] with z a b h u
  exact h (b (a.mp (mem_filter.mpr ((Release.in_holes z.fits).mp u))))

theorem neighbors : ∀ᶠ z in bulk, slots z →
    ∀ y ∈ Flank.neighbors z.i, y ∉ Release.holes z.fits := by
  filter_upwards [below.inverse.via not_hole,below.inverse.via (ahead.via not_hole),
    below.inverse.via (ahead.via (below.inverse.via not_hole)),below.inverse.via retained_at]
    with z a b c e h y v
  simp only [Flank.neighbors,mem_insert,mem_singleton] at v
  rcases v with rfl|rfl|rfl
  · exact a (exposed (.inl h.1))
  · change retained (below.inverse.go z).i ∉ _
    rw [← e.1]; exact b (exposed h.2.2.1)
  change upper (below.inverse.go z).i ∉ _
  rw [← e.2]; exact c (small h.2.2.2)


end Side
end Scene
end
end HP3D.Profile
