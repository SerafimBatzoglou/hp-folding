module

public import HP3D.TransferPatterns

/-! At depths at most four, the source is always erased. For a three-run the first request faces the second member of the target four-run. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Transfer
open Run Terminal Trade EvenRun Extension

theorem prior_safe : ∀ᶠ z in bulk, D (p z) → Y z := by
  filter_upwards [before.via next_safe,next_previous] with z a b d
  have u := a d
  rwa [show ahead.go (before.go z) = z from b] at u

theorem clear_erased : ∀ᶠ z in bulk, erased z → ¬payable z → clearBill z := by
  filter_upwards [tail_info,erase_iff,EvenRun.sufficient] with z a b c e u
  exact ⟨u,fun g => (b.mp e).2 (a g).2.2.2.2,fun g => (c g).2.2.1 e⟩

theorem prefix_pair {n : ℕ} {z : Scene} (e : n ∈ depths) (u : prefixAt n z) :
    D z ∧ D (p z) := by
  have t := (range_depth e).1
  exact ⟨u.1 0 (by omega),u.1 1 (by omega)⟩

theorem phase : ∀ᶠ z in bulk, ∀ n, Pattern n z → erased z := by
  filter_upwards [shapes,safe_target,below.via prior_safe,alternate,late_iff,across,
    before.via erase_iff,before.via (before.via safe_target),
    below.via (before.via (before.via prior_safe))]
    with z f u a t l g e v y n h
  have d := prefix_pair h.bound h.middle
  rcases f n h with m|⟨rfl,b,w⟩
  · exact u m (a d.2)
  have j : Y (pp (low z)) := y (h.middle.1 3 (by decide))
  rw [g.2.1] at j
  have q := v w j
  exact (t (l.mpr ⟨h.active,b⟩) (reserve d.1)).mpr fun m => (e.mp m).2 q

theorem options : ∀ᶠ z in bulk, ∀ n, Pattern n z → relayable z := by
  filter_upwards [phase,clear_erased,safe_ineligible,below.via prior_safe,below.via blocked_after,
    slant.via blocked_after,after_below,below.via Run.backward]
    with z e d u a l b g v n h
  have y := a (prefix_pair h.bound h.middle).2
  have q := e n h
  refine ⟨d q (u y),⟨mt l (h.far 0 (by omega)),?_⟩,h.partner,.inl q⟩
  have x := h.far 1 (by have m := (range_depth h.bound).1; omega)
  intro r
  apply x
  change M (before.go (below.go (below.go z)))
  rw [← v,g]
  exact b r

theorem allowed : ∀ᶠ z in bulk, event z → relayable z ∧ erased z := by
  filter_upwards [decode,options,phase] with z a b t
  rintro ⟨n,g,h⟩
  exact ⟨b n (a n g h),t n (a n g h)⟩

end Transfer
end Scene
end
end HP3D.Profile
