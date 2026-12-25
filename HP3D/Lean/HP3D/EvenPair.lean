module

public import HP3D.EvenStart

/-! The pairing phase is forced on a qualifying length-two or length-four window, and the correct length and start type are unique. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace EvenRun
open Run Terminal Trade

def initial (b : Bool) (z : Scene) := if b then ppp z else p z

structure Fits (c : Code) (z : Scene) : Prop where
  legal : c ∈ codes
  active : D z
  second : D (p z)
  target : Y (low z)
  prior : M (low (p z))
  longer : c.1 = true → D (pp z) ∧ D (ppp z) ∧ M (low (pp z)) ∧ M (low (ppp z))
  start : onset c.2.1 (initial c.1 z)
  ending : c.2.2 = decide (D (next z))
  free : c.2.2 = true → ¬M (low (next z))
  avoid : c.1 = false → c.2.1 = .lifted → c.2.2 = false → ¬D (low (p z))

variable {c : Code} {z : Scene}

theorem short (h : Fits c z) (g : c.1 = false) :
    F (pp z) ∧ M (low (pp z)) := by
  have d := h.start
  rw [initial,ite_eq_right (by simp [g])] at d
  rcases (mem_filter.mp h.legal).2.1 g with f|f <;> rw [f] at d
  · exact ⟨d.1,Release.fresh_reserved d.2⟩
  exact ⟨d.1,reserve (F_info d.2.1).1⟩

theorem earlier (h : Fits c z) : D (pp z) ∧ M (low (pp z)) := by
  cases b : c.1
  · exact ⟨(F_info (short h b).1).1,(short h b).2⟩
  exact ⟨(h.longer b).1,(h.longer b).2.2.1⟩

def key (z : Scene) : Code :=
  let b := decide (¬F (pp z))
  (b,kind (initial b z),decide (D (next z)))

theorem fits_key : ∀ᶠ z in bulk, ∀ c, Fits c z → c = key z := by
  filter_upwards [before.via (before.via first_iff),before.via start_key,
    before.via (before.via (before.via start_key))] with z e u v c h
  have a : c.1 = decide (¬F (pp z)) := by
    cases b : c.1
    · simp [(short h b).1]
    have d : ¬F (pp z) := fun g => (e.mp g).2 (h.longer b).2.1
    simp [d]
  refine Prod.ext a (Prod.ext ?_ h.ending)
  change c.2.1 = kind (initial (decide (¬F (pp z))) z)
  rw [← a]
  have q := h.start
  unfold initial at q ⊢
  by_cases m : c.1 = true
  · rw [ite_eq_left m] at q ⊢
    exact v _ q
  rw [ite_eq_right m] at q ⊢
  exact u _ q

theorem opening : ∀ᶠ z in bulk, D (p z) → M (low (p z)) → D z →
    ∀ k, onset k (p z) → erased (p z) := by
  filter_upwards [before.via first_pair,next_previous] with z d e
  rw [show next (before.go z) = z from e] at d
  exact d

theorem pair : ∀ᶠ z in bulk, ∀ c, Fits c z → erased (p z) := by
  filter_upwards [opening,before.via (before.via opening),
    before.via alternate,before.via late_iff,before.via (before.via alternate),
    before.via (before.via late_iff)] with z u v a b g t c h
  have q := h.start
  unfold initial at q
  split at q
  next m =>
    obtain ⟨d,e,f,w⟩ := h.longer m
    have y := v e w d _ q
    have r : ¬erased (pp z) := fun x => (g (t.mpr ⟨d,e⟩) f).mp x y
    exact (a (b.mpr ⟨h.second,d⟩) h.prior).mpr r
  exact u h.second h.prior h.active _ q

end EvenRun
end Scene
end
end HP3D.Profile
