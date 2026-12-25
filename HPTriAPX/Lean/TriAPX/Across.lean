module
public import TriAPX.CellRuns

/-! Horizontal pieces whose extreme abscissas occur only at the
two designated endpoints. Concatenation gives a simple path. -/
@[expose] public section
namespace TriAPX.Patch

structure Across (y l r : ℤ) where
  path : Route
  start : path.start = (l,y)
  finish : path.finish = (r,y)
  sites : ∀ {z}, path.visits z → l ≤ z.1 ∧ z.1 ≤ r ∧ (z.1 = l ∨ z.1 = r → z.2 = y)

namespace Across
variable {y l r b : ℤ} (X : Across y l r) (Y : Across y r b)

include X in
theorem ordered : l ≤ r := by
  have h := X.sites (z := X.path.start) ⟨0,le_rfl,X.path.nonneg,rfl⟩
  rw [X.start] at h
  exact h.2.1

theorem meet : X.path.Meets Y.path where
  edge := X.finish.trans Y.start.symm
  overlap z a c := by
    have t := X.sites a
    have e := le_antisymm t.2.1 (Y.sites c).1
    rw [X.finish]
    exact Prod.ext e (t.2.2 (Or.inr e))

def join : Across y l b where
  path := X.path.append Y.path (X.meet Y)
  start := (Route.append_start ..).trans X.start
  finish := (Route.append_finish ..).trans Y.finish
  sites h := by
    rw [Route.append_visits] at h
    have := X.ordered
    have := Y.ordered
    rcases h with h|h
    · have := X.sites h; omega
    have := Y.sites h; omega

theorem joinLen : (X.join Y).path.len = X.path.len+Y.path.len := rfl

theorem joinSites {z : Site} : (X.join Y).path.visits z ↔ X.path.visits z ∨ Y.path.visits z :=
  Route.append_visits _ _ (X.meet Y) z

theorem first {t : ℤ} (h : t ≤ X.path.len) : (X.join Y).path.atTime t = X.path.atTime t :=
  Route.earlier _ _ (X.meet Y) h

theorem second {t : ℤ} (h : 0 ≤ t) :
    (X.join Y).path.atTime (X.path.len+t) = Y.path.atTime t := Route.later _ _ (X.meet Y) h

def flat (y : ℤ) (h : l ≤ r) : Across y l r where
  path := {
    len := r-l
    atTime := fun t => (l+t,y)
    nonneg := sub_nonneg.mpr h
    step := by intros; simp [Adj,dirs]
    simple := by intros; simp_all }
  start := by simp [Route.start]
  finish := by simp [Route.finish]
  sites m := by
    obtain ⟨i,u,v,rfl⟩ := m
    change i ≤ r-l at v
    simp; omega

theorem flatSites (h : l ≤ r) {z : Site} (m : (flat y h).path.visits z) :
    l ≤ z.1 ∧ z.1 ≤ r ∧ z.2 = y := by
  obtain ⟨i,u,v,rfl⟩ := m
  change i ≤ r-l at v
  simp [flat]; omega

end Across
end TriAPX.Patch
