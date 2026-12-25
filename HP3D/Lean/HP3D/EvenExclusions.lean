module

public import HP3D.EvenPair

/-! The last position cannot have earned a RUNTRADE or isolated-pair discount. Earlier terminal tests also fail. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace EvenRun
open Run Terminal Trade

theorem three_info : ∀ᶠ z in bulk, endThree z →
    F (pp z) ∧ ¬D (next z) ∧ F (low (pp z)) ∧ D (low (p z)) := by
  filter_upwards [before.via (before.via three_iff),before.via (before.via trio_lift),
    next_previous,before.via next_previous] with z t l u v h
  have a := t.mp h.1
  have b := (l h).2.2.1
  rw [show next (before.go (before.go z)) = before.go z from v] at a b
  rw [show next (before.go z) = z from u] at a
  exact ⟨a.1,a.2.2.2,((signal_and ..).mp h.2.1).1,b⟩

theorem four_info : ∀ᶠ z in bulk, endFour z →
    F (ppp z) ∧ ¬D (next z) ∧ Y (low (ppp z)) := by
  filter_upwards [before.via (before.via (before.via four_iff)),
    before.via (before.via (before.via four_targets)),next_previous,before.via next_previous,
    before.via (before.via next_previous)] with z t l u v w h
  have a := t.mp h.1
  rw [show next (before.go (before.go (before.go z))) = before.go (before.go z) from w,
    show next (before.go (before.go z)) = before.go z from v,
    show next (before.go z) = z from u] at a
  exact ⟨a.1,a.2.2.2.2,(l.mp h.2).1⟩

theorem disjoint : ∀ᶠ z in bulk, ∀ c, Fits c z → ¬claimed z := by
  filter_upwards [three_info,four_info,before.via (before.via first_iff),
    before.via (before.via (before.via first_iff))] with z t l a b c h m
  have q := h.start
  unfold initial at q
  rcases m with m|m
  · obtain ⟨f,u,v,d⟩ := t m
    have y : c.1 = false := by
      cases e : c.1
      · rfl
      exact ((a.mp f).2 (h.longer e).2.1).elim
    rw [ite_eq_right (by simp [y])] at q
    rcases (mem_filter.mp h.legal).2.1 y with e|e
    · rw [e] at q
      exact (wall_iff.mp (F_info v).2.1).2 q.2
    exact h.avoid y e (h.ending.trans (decide_eq_false u)) d
  obtain ⟨f,u,v⟩ := l m
  have y : c.1 = true := by
    cases e : c.1
    · exact ((a.mp (short h e).1).2 (F_info f).1).elim
    rfl
  rw [ite_eq_left y] at q
  have r := (b.mp f).2
  cases k : c.2.1 <;> rw [k] at q
  · have w := (mem_filter.mp h.legal).2.2 y k
    exact Bool.noConfusion (w.symm.trans (h.ending.trans (decide_eq_false u)))
  · exact (safe_iff.mp v).2.1 q.2.1
  · exact r q.1
  · exact r (F_info q.1).1
  exact r (F_info q.1).1

theorem usable : ∀ᶠ z in bulk, ∀ c, Fits c z →
    Trade.surplus z ∧ ¬claimed z ∧ ¬Isolated.pattern z := by
  filter_upwards [pair,disjoint,consumed,blocked_iff,ahead.via blocked_iff,
    safe_ineligible,before.via duet_iff,before.via first_iff]
    with z v b e g u a f r c h
  obtain ⟨d,m⟩ := earlier h
  have t : ¬tail z := fun j => (r.mp (f.mp j).1.1).2 d
  have w : ¬blocked (next z) := by
    intro y
    obtain ⟨p,q⟩ := u.mp y
    exact h.free (h.ending.trans (decide_eq_true p)) q
  have i := g.mpr ⟨h.active,(wall_iff.mp (safe_wall h.target)).1⟩
  exact ⟨e i w (v c h) (a h.target) t,b c h,fun j => j.2.2.1.2.1 d m⟩

end EvenRun
end Scene
end
end HP3D.Profile
