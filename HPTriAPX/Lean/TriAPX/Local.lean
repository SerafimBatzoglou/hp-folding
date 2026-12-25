module
public import TriAPX.Score
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The finite link of a site. Two inequalities replace planar Euler
counting in the upper bound. Both are checked by kernel reduction. -/
@[expose] public section
namespace TriAPX
open Finset

def normals : Finset Site := {(2,-1), (1,1), (-1,2), (-2,1), (-1,-1), (1,-2)}

theorem card_normals : normals.card = 6 := by decide +kernel

def proj (u x : Site) : ℤ := u.1*x.1 + u.2*x.2

theorem proj_add (u x y : Site) : proj u (x+y) = proj u x + proj u y := by
  simp only [proj, Prod.fst_add, Prod.snd_add, Int.mul_add]
  omega

/-- Which directions could have a supporting line at a site whose
occupied neighbor directions are exactly D? -/
def supports (D : Finset Site) : Finset Site :=
  normals.filter fun u => ∀ d ∈ D, proj u d ≤ 0

/-- Unoccupied neighbors already adjacent to an occupied neighbor. -/
def shared (D : Finset Site) : Finset Site :=
  (dirs \ D).filter fun v => ∃ d ∈ D, Adj d v

set_option maxHeartbeats 2000000 in
theorem link_counts : ∀ D ∈ dirs.powerset, 0 < D.card → D.card ≤ 4 →
    2 ≤ (shared D).card ∧ D.card + (supports D).card ≤ 4 := by
  decide +kernel

end TriAPX
