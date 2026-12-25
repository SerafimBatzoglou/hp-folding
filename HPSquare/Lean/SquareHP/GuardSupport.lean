module

public import SquareHP.GuardTraces

/-! At the two abutting guard lines a point of a straight extension
    already belongs to its own middle trace. This also handles any
    other points of the middle on those lines. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open Draw
variable {s : Size} {B : s.Program} {v : Positions} {R : Regions}
  {i j : ℕ} {p : Site} (d : B.Section i (v i) (R i))

namespace Section
include d

theorem inner_ends : R i (0,↑i) ∧ R i (↑B.S,↑i) := by
  have u := d.trace.ends (s.guard_ranks i).2.1.le (B.ticks_mono i)
  rwa [d.start,d.finish] at u

theorem restrict_sites (u : B.extendSites R i p) (l : 0 ≤ p.1) (h : p.1 ≤ B.S) : R i p := by
  rcases u with (u|u)|u
  · rw [show p = (0,↑i) from Prod.ext (le_antisymm u.2.2 l) u.1]
    exact d.inner_ends.1
  · exact u
  rw [show p = (↑B.S,↑i) from Prod.ext (le_antisymm h u.2.1) u.1]
  exact d.inner_ends.2

theorem outer_height (u : B.extendSites R i p) (a : p.1 < 0 ∨ ↑B.S < p.1) : p.2 = ↑i := by
  rcases u with (u|u)|u
  · exact u.1
  · have := d.width p u
    omega
  exact u.1

theorem horizontal_bounds (u : B.extendSites R i p) :
    s.westX ≤ p.1 ∧ p.1 ≤ B.eastX ∧ (p.1 = s.westX ∨ p.1 = B.eastX → p.2 = ↑i) := by
  have := s.guard_positive
  have c := d.outer_height u
  unfold westX eastX
  rcases u with (u|u)|u
  · unfold horiz westX at u
    omega
  · have := d.width p u
    omega
  unfold horiz eastX at u
  omega

end Section

theorem MiddleRows.outer_exclusive {E : Finset ℕ} (m : B.MiddleRows E v R)
    (a : i ≤ 20) (b : j ≤ 20) (u : B.extendSites R i p) (w : B.extendSites R j p) : i = j := by
  have x := m.section_at i a
  have y := m.section_at j b
  by_cases h : 0 ≤ p.1 ∧ p.1 ≤ B.S
  · exact m.exclusive i a j b p (x.restrict_sites u h.1 h.2) (y.restrict_sites w h.1 h.2)
  have g : p.1 < 0 ∨ ↑B.S < p.1 := by omega
  exact Int.ofNat_inj.mp ((x.outer_height u g).symm.trans (y.outer_height w g))

end SquareHP.Rails.Size.Program
