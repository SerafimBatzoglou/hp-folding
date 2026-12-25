module

public import HP3D.FlankSchedule

/-! The far column is short. Its predecessor cannot end a two-demand run and cannot slide a long into this column. -/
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

def clear (z : Scene) := ¬sees Profile.long z ∧ ¬D (next z) ∧
  (Exchange.Single z → D (p z) → ¬D (p (p z)))

theorem small {z : Scene} (h : clear z) : ¬D z := by
  have t := h.1
  simp only [D,read_test,missed,Scan.miss,Bool.and_eq_true]
  rw [read_test] at t
  exact fun d => t d.1

theorem no_double : ∀ᶠ z in bulk, clear z → D (p z) → ¬D (p (p z)) := by
  filter_upwards [Transfer.prior_safe] with z a h d
  have v := (safe_iff.mp (a d)).1
  have m := h.1
  apply h.2.2 _ d
  simp only [Exchange.Single,read_test,positive,Profile.long,Exchange.unitGap,decide_eq_true_eq]
    at m v ⊢
  omega

theorem demand {z : Scene} (d : marked z = .demand) : D z := by
  by_contra n
  rw [Assembly.read,ite_eq_right n] at d
  split at d <;> contradiction

variable (q : Event)
theorem finish_test : ∀ᶠ z in bulk, ∀ i, At z i →
    roles q z z.i.1 i = .finish → D z ∧ D (p z) := by
  filter_upwards [prior_mark] with z b i a d
  have t := authority q z _ _ (show roles q z z.i.1 i ≠ .keep by rw [d]; decide)
  rw [d] at t
  have e := t.order
  rw [t.prior,a.place] at e
  change decideRole _ (tag z) _ = _ at e
  simp only [Role.prior,decideRole,b] at e
  split at e
  · contradiction
  split at e
  next c => exact ⟨demand c.1,demand c.2⟩
  contradiction

theorem resume_test (z : Scene) (i : ℕ) (a : At z i)
    (d : roles q z z.i.1 i = .resumeLong) : D z := by
  have t := authority q z _ _ (show roles q z z.i.1 i ≠ .keep by rw [d]; decide)
  rw [d] at t
  have e := t.order
  rw [t.prior,a.place] at e
  simp only [Role.prior,decideRole] at e
  split at e
  next c => exact demand c
  contradiction

theorem slide_test (v : Suitable q) : ∀ᶠ z in bulk, ∀ i, At z i →
    roles q z z.i.1 i = .slideLong → D (next z) := by
  filter_upwards [right_step,ahead_eq,interior] with z t e h i a d
  have r := ((scheduled q z v).typed _ (index_ok h).1).forward i (.inr (.inr d))
  have w : roles q z z.i.1 (i+1) = .resumeLong := by simpa [Role.pairs,d] using r
  apply resume_test q _ _ (t i a)
  change roles q z (next z).i.1 (i+1) = _
  rwa [show (next z).i.1 = z.i.1 from e.1]

theorem first_test : ∀ᶠ z in bulk, ∀ i, At z i →
    (roles q z z.i.1 i).first → D z := by
  filter_upwards [erased_miss] with z t i a d
  exact t (started q z a d).2.1


end Side
end Scene
end
end HP3D.Profile
