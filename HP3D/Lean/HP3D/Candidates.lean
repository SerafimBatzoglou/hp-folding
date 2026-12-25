module

public import HP3D.Causes

/-! All ordinary forced deletions survive except for the three extra cancellation types. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

theorem donation : ∀ᶠ z in bulk, donate z → B z ∧ ¬F z ∧ ¬sees positive z := by
  filter_upwards [interior] with z d h
  have g := (inner_ok d).1
  obtain ⟨a,b,c⟩ := Release.zero z.fits h g
  exact ⟨wall_iff.mpr ⟨a,c⟩,b,fun t =>
    Bool.noConfusion (t.symm.trans (Release.zero_not_positive z.fits h g))⟩

theorem revised : ∀ᶠ z in bulk, change z → candidate z := by
  filter_upwards [below.via donation] with z d h
  rcases h with ⟨a,b,_⟩|⟨a,b⟩|⟨a,b,_⟩
  · exact ⟨a,(F_info b).2.1⟩
  · exact ⟨a,(d b).1⟩
  exact ⟨(F₁_iff.mp a).1,(F_info (FL_info b).1).2.1⟩

theorem distinct_changes : ∀ᶠ z in bulk,
    (lift z → ¬pass z) ∧ (pass z → ¬fill z) ∧ (lift z → ¬fill z) := by
  filter_upwards [below.via donation,below.via (below.via empty_iff)] with z d e
  exact ⟨fun a b => (d b.2).2.1 a.2.1,fun a b => (d a.2).2.1 (FL_info b.2.1).1,
    fun a b => (e.mp a.2.2).1 (wall_iff.mp (safe_wall b.2.2)).1⟩

def blocked (z : Scene) := z.s.blocked z.a z.r z.i.1 z.i.2 = true

theorem blocked_iff : ∀ᶠ z in bulk, blocked z ↔ D z ∧ M (below.go z) := by
  filter_upwards [interior,target_read] with z h p
  rw [blocked,blocked_band _ _ (active_ok h) (inner_ok h).1,Bool.and_eq_true,M,p]; rfl

theorem erase_iff : ∀ᶠ z in bulk,
    erased z ↔ (blocked z ∧ ¬canceled z) ∧ ¬erased (before.go z) := by
  filter_upwards [interior,before_eq] with z h e
  have u := inner_ok h
  simp only [erased,Move.go,e.1,e.2]
  rw [Release.recurrence z.fits (index_ok h).1 u,
    Release.cancelled_iff z.fits (active_ok h) u.1]
  rfl

theorem erased_miss : ∀ᶠ z in bulk, erased z → D z := by
  filter_upwards [erase_iff,blocked_iff] with z e d h
  exact (d.mp (e.mp h).1.1).1

theorem survive : ∀ᶠ z in bulk, candidate z → ¬change z → erased z := by
  filter_upwards [erase_iff,blocked_iff,causes,first_iff,before.via erased_miss]
    with z er b c f q h n
  obtain ⟨u,v⟩ := wall_iff.mp h.2
  obtain ⟨d,p⟩ := f.mp h.1
  exact er.mpr ⟨⟨b.mpr ⟨d,u⟩,fun g => v ((c.mp g).resolve_right n).2⟩,fun t => p (q t)⟩

theorem safe_target : ∀ᶠ z in bulk, F z → Y (below.go z) → erased z := by
  filter_upwards [survive,below.via donation] with z s d f y
  refine s ⟨f,safe_wall y⟩ ?_
  have h := safe_iff.mp y
  rintro (a|a|a)
  · exact h.2.1 a.2.1
  · exact (d a.2).2.2 h.1
  exact h.2.1 (FL_info a.2.1).1

theorem vertical_survival : ∀ᶠ z in bulk,
    F z → candidate (below.go z) → ¬fill z → erased z := by
  filter_upwards [survive,below.via donation,below.via (below.via empty_iff)]
    with z s d e f v m
  refine s ⟨f,(F_info v.1).2.1⟩ ?_
  rintro (a|a|a)
  · exact (e.mp a.2.2).1 (wall_iff.mp v.2).1
  · exact (d a.2).2.1 v.1
  exact m a

theorem diagonal_survival : ∀ᶠ z in bulk, F z → F (slant.go z) → erased z := by
  filter_upwards [safe_target,slant.via next_safe,above_before] with z s a e f d
  apply s f
  rw [← e]
  exact a (F_info d).1

end Scene
end
end HP3D.Profile
