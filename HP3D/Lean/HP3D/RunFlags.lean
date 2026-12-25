module

public import HP3D.FoundationPrice

/-! Flags for additional edge credits from a pair containing a noninitial request. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Run
def trailing := bothAt missed (previous missed)
def middle := bothAt trailing (after missed)
def starting := bothAt firstD (after missed)
def third := bothAt trailing (previous trailing)
def second := bothAt trailing (negated (previous trailing))
def either : Test := fun a i => doubleM a i || fresh a i
def more := bothAt doubleM (negated fresh)

abbrev Late := sees trailing
abbrev Mid := sees middle
abbrev Start := sees starting
abbrev More := sees more

def anchor := meet below Late T
def double := meet below Mid More
def first := meet below F Y

theorem late_iff : ∀ᶠ z in bulk, Late z ↔ D z ∧ D (before.go z) := by
  filter_upwards [previous_test] with z e
  unfold Late trailing D
  rw [signal_and,e]; rfl

theorem late_no_head : ∀ᶠ z in bulk, Late z → ¬F z := by
  filter_upwards [late_iff,first_iff] with z e f t k
  exact (f.mp k).2 (e.mp t).2

theorem mid_iff : ∀ᶠ z in bulk, Mid z ↔ Late z ∧ D (ahead.go z) := by
  filter_upwards [next_test] with z e
  unfold Mid middle D
  rw [signal_and,e]

theorem advance : ∀ᶠ z in bulk, D z → D (ahead.go z) → Late (ahead.go z) := by
  filter_upwards [ahead.via late_iff,ahead.undo] with z v e p q
  exact v.mpr ⟨q,by change D (ahead.inverse.go (ahead.go z)); rwa [e]⟩

theorem reserve {z : Scene} (h : D z) : M z := by
  rw [D,read_test,missed,Scan.miss,Bool.and_eq_true,decide_eq_true_eq] at h
  simp [M,read_test,reserved,positive,show Scan.gap z.data z.ptr ≠ 0 by omega]

theorem long_partner : ∀ᶠ z in bulk, D (ahead.go z) → ¬S z := by
  filter_upwards [next_test] with z t e
  rw [D,t,read_test,after,missed,Scan.miss,Bool.and_eq_true,decide_eq_true_eq] at e
  rw [S,read_test,oneNext,decide_eq_true_eq]
  omega

theorem twin : ∀ᶠ z in bulk, sees doubleM z ↔ M z ∧ M (ahead.go z) := by
  filter_upwards [next_test] with z e
  unfold doubleM M
  rw [signal_and,e]

theorem more_iff : ∀ᶠ z in bulk, More z ↔ (M z ∧ M (ahead.go z)) ∧ ¬T z := by
  filter_upwards [twin] with z e
  rw [More,more,signal_and,e,signal_not]

theorem fresh_info : ∀ᶠ z in bulk, T z → M z ∧ ¬M (before.go z) := by
  filter_upwards [previous_test] with z e h
  refine ⟨Release.fresh_reserved h,?_⟩
  rw [M,e,read_test]
  rw [T,read_test,fresh,Bool.and_eq_true,Bool.not_eq_true'] at h
  exact fun v => Bool.noConfusion (v.symm.trans h.2)

theorem classify {z : Scene} (t : sees either z) : sees doubleM z ∨ T z := by
  simpa only [T,read_test,either,Bool.or_eq_true] using t

theorem forward : ∀ᶠ z in bulk, below.go (ahead.go z) = ahead.go (below.go z) := by
  filter_upwards [ahead.combine below,below.combine ahead] with z a b
  rw [a,b]; rfl

theorem backward : ∀ᶠ z in bulk, below.go (before.go z) = before.go (below.go z) := by
  filter_upwards [before.combine below,below.combine before] with z a b
  rw [a,b]; rfl

end Run

end Scene
end
end HP3D.Profile
