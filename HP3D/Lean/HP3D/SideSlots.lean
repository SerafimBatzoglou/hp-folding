module

public import HP3D.SideExclusions

/-! One pair of tests covers the current start. The stronger pair also covers a preceding start when it consumed the request. -/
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
open Run Terminal

namespace Table

theorem up_next : ∀ᶠ z in bulk, above (next z) = next (above z) := by
  filter_upwards [ahead.combine below.inverse,below.inverse.combine ahead] with z a b
  unfold above next
  rw [a,b]; rfl

theorem up_previous : ∀ᶠ z in bulk, above (p z) = p (above z) := by
  filter_upwards [before.combine below.inverse,below.inverse.combine before] with z a b
  unfold above p
  rw [a,b]; rfl

theorem clear_read : ∀ᶠ z in bulk, sees clearMask z → Side.clear z := by
  filter_upwards [ahead_bit,prior_bit,before.via previous_test] with z a b c h
  have e : sees (previous missed) (p z) ↔ D (p (p z)) := (c missed).symm
  rw [clearMask,test_iff] at h
  simp only [Bool.and_eq_true,deny,a,b,at_bit,e] at h
  exact ⟨h.1.1,h.1.2,fun g u v => h.2 ⟨⟨g,u⟩,v⟩⟩

theorem near_read : ∀ᶠ z in bulk, ∀ d, sees (nearMask d) z →
    ¬M z ∧ (¬M (next z) ∨ T (next z)) ∧ (d = false → ¬M (p z)) := by
  filter_upwards [ahead_bit,prior_bit,ahead.via Bypass.head,previous_next] with z a b t e d h
  rw [nearMask,test_iff] at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,deny,a,b,at_bit] at h
  refine ⟨h.1.1,h.1.2.imp_right (fun k => t.mpr ⟨k,?_⟩),fun f =>
    h.2.resolve_left (by simp [f])⟩
  rw [show p (ahead.go z) = z from e]
  exact h.1.1

theorem far_read : ∀ᶠ z in bulk, ∀ d, sees (farMask d) z →
    Side.clear z ∧ Side.clear (next z) ∧ (d = false → Side.clear (p z)) := by
  filter_upwards [ahead_bit,prior_bit,clear_read,ahead.via clear_read,
    before.via clear_read] with z a b t u v d h
  rw [farMask,test_iff] at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,a,b,at_bit] at h
  exact ⟨t h.1.1,u h.1.2,fun f => v (h.2.resolve_left (by simp [f]))⟩

theorem both_slots : ∀ᶠ z in bulk, ∀ d, sees (nearMask d) (above z) →
    sees (farMask d) (above (above z)) → slots z ∧ (d = false → slots (p z)) := by
  filter_upwards [below.inverse.via near_read,below.inverse.via (below.inverse.via far_read),
    below.inverse.via up_next,up_previous,below.inverse.via up_previous,
    below.inverse.via next_previous] with z a b u v w e d h g
  obtain ⟨x,y,t⟩ := a d h
  obtain ⟨m,n,r⟩ := b d g
  change above (next (above z)) = next (above (above z)) at u
  refine ⟨⟨x,m,y,by rw [u]; exact n⟩,?_⟩
  intro l
  change above (p (above z)) = p (above (above z)) at w
  rw [slots,v,w,show next (p (above z)) = above z from e]
  exact ⟨t l,r l,.inl x,m⟩

end Table

end Side
end Scene
end
end HP3D.Profile
