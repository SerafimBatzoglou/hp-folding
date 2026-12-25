module

public import HP3D.SideSlots

/-! Read any one of the 66 products directly on five rows. The kernel checklist supplies all local exclusions and price caps. -/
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

def Rule.hit (r : Rule) (z : Scene) :=
  admitted (readS z) (readT (low z)) (readG (low (low z))) r ∧
    sees (nearMask r.fixed) (above z) ∧ sees (farMask r.fixed) (above (above z))

theorem slope : ∀ᶠ z in bulk, S (p z) → Exchange.Single z := by
  filter_upwards [before.via single_after,next_previous] with z a b d
  have x := a.mp d
  rw [show next (before.go z) = z from b] at x
  exact x

theorem protects_at : ∀ᶠ z in bulk, ∀ r ∈ rules, r.hit z → secure z := by
  filter_upwards [perspective,both_slots,below.inverse.via erased_miss,
    below.via survives_only,below.via (before.via survives_only),below.via slope,
    after_below] with z a e b c d l m r j x
  have h := good (unique j x.1).2
  have v := a h.live
  have t := (e r.fixed x.2.1 x.2.2).1
  refine ⟨fun p => t.1 (Run.reserve (b p)),fun f => ⟨secure_below v h f c,?_⟩⟩
  rw [← m]
  exact secure_skew v h f (fun w => (d w).1) l

theorem request : ∀ᶠ z in bulk, ∀ r ∈ rules, r.hit z → Request z r.points := by
  filter_upwards [perspective,both_slots,protects_at,causes,blocked_iff,payment_flags,
    short_iff,zero_iff,Transfer.decode,below.via late_iff]
    with z a b c d e u n w y l r j x
  have h := good (unique j x.1).2
  have v := a h.live
  have t := b r.fixed x.2.1 x.2.2
  refine ⟨e.mpr ⟨v.source.on,v.target.active.mp h.busy⟩,no_cancel v h d,
    no_terminal v h (fun o => (u o).2.1) (fun o => (n.mp o).2.2) (fun o => (w.mp o).2.2.2),
    no_transfer v h y l.mpr,t.1,fun o => t.2 ?_,c r j x,?_,?_,?_,?_,?_⟩
  · exact Bool.not_eq_true _ |>.mp (mt h.fixed (v.fixed o))
  · exact_mod_cast h.cap
  · intro o; exact_mod_cast h.small (.inl (v.source.one.mpr o))
  · intro o; exact_mod_cast h.small (.inr (v.swap o))
  · intro o
    obtain ⟨p,q⟩ := v.nextBlocked.mp o
    exact_mod_cast h.cut ⟨p,.inl q⟩
  intro o m
  exact_mod_cast h.cut ⟨v.source.pair.mpr m,.inr (v.fixed o)⟩

theorem exclusive {z : Scene} {r u : Rule} (e : r ∈ rules) (d : u ∈ rules)
    (a : r.hit z) (b : u.hit z) : r = u :=
  (List.singleton_inj.mp ((unique e a.1).1.symm.trans (unique d b.1).1))

end Table

end Side
end Scene
end
end HP3D.Profile
