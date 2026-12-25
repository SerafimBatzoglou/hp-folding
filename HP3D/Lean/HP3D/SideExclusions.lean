module

public import HP3D.SideContext

/-! Except at an already occupied partner, every passing guard rules out access. The remaining local tests exclude the competing changes one by one. -/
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

variable {s : Source} {t : Target} {g : Guard} {r : Rule} {z : Scene}
  (v : View s t g z) (h : Good s t g r)
include v h

theorem protected_access (e : Terminal.access z) : ¬F z ∧ blocked (next z) := by
  obtain ⟨⟨a,b⟩,c⟩ := h.covered (v.can e)
  exact ⟨mt v.source.head.mpr a,v.nextBlocked.mpr ⟨b,c⟩⟩

theorem no_fill (a : S z) (b : viaFill z) : False :=
  h.vacant ⟨⟨v.source.one.mpr a,v.target.long b.1⟩,v.safe.mpr b.2⟩

theorem no_cancel (e : canceled z ↔ bypass z ∨ change z) : ¬canceled z := by
  intro w
  rcases e.mp w with a|a|a|a
  · exact h.bypass ⟨v.source.head.mpr a.1,v.target.fresh a.2⟩
  · exact (protected_access v h (.inl a.2)).1 a.1
  · exact (protected_access v h (.inr a.2)).1 a.1
  exact no_fill v h (F₁_iff.mp a.1).2 a.2

theorem no_terminal (b : payable z → ¬blocked (next z)) (u : N₁ z → S z)
    (q : lastZero z → Terminal.access z) : ¬payable z := by
  intro w
  have d := b w
  have n : ¬Terminal.access z := fun x => d (protected_access v h x).2
  rcases w with (⟨m,a|a⟩|a)|a
  · exact n a
  · exact no_fill v h (u m) a
  · exact n a.2
  exact n (q a)

theorem no_transfer (d : ∀ n ∈ Transfer.depths, Transfer.branch n z → Transfer.Pattern n z)
    (b : D (low z) ∧ D (p (low z)) → Late (low z)) : ¬Transfer.event z := by
  rintro ⟨n,m,u⟩
  have x := d n m u
  have f := x.far 0 (by omega)
  exact h.draw ⟨⟨v.source.one.mpr x.partner,
    v.target.late (b (Transfer.prefix_pair m x.middle)) x.single⟩,mt v.here.mp f⟩

omit v h in
theorem survives_only : ∀ᶠ z in bulk, erased z → M (low z) ∧ (F z → ¬T (low z)) := by
  filter_upwards [erase_iff,blocked_iff,causes] with z a b c e
  obtain ⟨x,n⟩ := (a.mp e).1
  exact ⟨(b.mp x).2,fun f t => n (c.mpr (.inl ⟨f,t⟩))⟩

theorem secure_below (a : F₁ z) (d : erased (low z) →
    M (low (low z)) ∧ (F (low z) → ¬T (low (low z))))
    (b : F₁ (low z)) : ¬erased (low z) := by
  intro e
  have u := h.edge
  simp only [protects,allows_iff,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,deny] at u
  exact ((u (v.source.firstOne.mpr a)).1 (v.target.short b)).elim
    (fun n => n (v.here.mpr (d e).1))
    (fun f => (d e).2 (F₁_iff.mp b).1 (v.fresh.mp f))

theorem secure_skew (a : F₁ z) (d : erased (p (low z)) → M (low (p (low z))))
    (u : S (p (low z)) → Exchange.Single (low z))
    (b : F₁ (p (low z))) : ¬erased (p (low z)) := by
  intro e
  have y := h.edge
  simp only [protects,allows_iff,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,deny] at y
  obtain ⟨f,m⟩ := F₁_iff.mp b
  exact (y (v.source.firstOne.mpr a)).2
    ⟨v.target.unit (u m),v.target.prior.mpr (F_info f).1⟩ (v.before.mpr (d e))

end Table

end Side
end Scene
end
end HP3D.Profile
