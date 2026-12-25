module

public import HP3D.RunFlags

/-! Actual deletion locations for a noninitial pair or a forced singleton. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Run

theorem blocked_after : ∀ᶠ z in bulk, erased z → M (below.go z) := by
  filter_upwards [erase_iff,blocked_iff] with z e b h
  exact (b.mp (e.mp h).1.1).2

theorem alternate : ∀ᶠ z in bulk, Late z → M (below.go z) →
    (erased z ↔ ¬erased (before.go z)) := by
  filter_upwards [late_iff,late_no_head,erase_iff,blocked_iff] with z l p e b h g
  have u : ¬canceled z := fun v => p h (Release.head_info z.fits v).2.2.1
  rw [e,and_iff_right (show blocked z ∧ ¬canceled z from ⟨b.mpr ⟨(l.mp h).1,g⟩,u⟩)]

theorem anchored : ∀ᶠ z in bulk, anchor z → erased z := by
  filter_upwards [alternate,backward,before.via blocked_after,below.via fresh_info]
    with z l e b t h
  obtain ⟨m,u⟩ := t h.2
  apply (l h.1 m).mpr
  rw [← e] at u
  exact mt b u

theorem both_ways : ∀ᶠ z in bulk, Mid z → sees doubleM (below.go z) →
    erased z ∨ (erased (before.go z) ∧ erased (ahead.go z)) := by
  filter_upwards [mid_iff,late_iff,below.via twin,alternate,ahead.via alternate,advance,
    forward,ahead.undo] with z m l t e u a f g h b
  obtain ⟨p,q⟩ := m.mp h
  obtain ⟨d,r⟩ := t.mp b
  rw [← f] at r
  have v := u (a (l.mp p).1 q) r
  change before.go (ahead.go z) = z at g
  rw [g] at v
  by_cases k : erased z
  · exact .inl k
  exact .inr ⟨not_not.mp (mt (e p d).mpr k),v.mpr k⟩

theorem if_either : ∀ᶠ z in bulk, Mid z → sees either (below.go z) →
    erased z ∨ (erased (before.go z) ∧ erased (ahead.go z)) := by
  filter_upwards [both_ways,anchored,mid_iff] with z b a m h v
  rcases classify v with e|e
  · exact b h e
  exact .inl (a ⟨(m.mp h).1,e⟩)

theorem ahead_late : ∀ᶠ z in bulk, Mid z → Late (ahead.go z) := by
  filter_upwards [mid_iff,advance,late_iff] with z m a l h
  obtain ⟨p,q⟩ := m.mp h
  exact a (l.mp p).1 q

theorem late_long : ∀ᶠ z in bulk, Late z → ¬S (before.go z) := by
  filter_upwards [late_iff,before.via long_partner,before.undo] with z l p e h
  change ahead.go (before.go z) = z at e
  rw [e] at p
  exact p (l.mp h).1

theorem not_followed : ∀ᶠ z in bulk, Late z → Y z := by
  filter_upwards [late_iff,before.via next_safe,before.undo] with z l p e h
  change ahead.go (before.go z) = z at e
  rw [e] at p
  exact p (l.mp h).2

end Run
end Scene
end
end HP3D.Profile
