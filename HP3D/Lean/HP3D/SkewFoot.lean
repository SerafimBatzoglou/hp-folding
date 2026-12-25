module

public import HP3D.SkewRegular

/-! Footprint coordinates on two consecutive diagonals. Contacts are available at distances one and two, plus two distinct directions to the next band. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


def foot (z X y : ℤ) : Cell := pt ((X+1)/2) y (z-X/2)

theorem at_foot (z X y : ℤ) :
    foot z X y 0=(X+1)/2 ∧ foot z X y 1=y ∧ foot z X y 2=z-X/2 := by
  simp [foot]

theorem sum_at (z X y : ℤ) :
    foot z X y 0 + foot z X y 2 = z+X%2 := by
  simp [foot]
  omega

theorem inject {z X Y h k : ℤ} (a : site (foot z X h) = site (foot z Y k)) :
    X=Y ∧ h=k := by
  have b := site_injective a
  have r := congrFun b 0
  have u := congrFun b 1
  have v := congrFun b 2
  simp [foot] at r u v
  omega

theorem even (z X y : ℤ) (e : X%2=0) :
    foot z (X+1) y=pt ((X+1)/2+1) y (z-X/2) := by
  apply extCell <;> simp [foot] <;> omega

theorem odd (z X y : ℤ) (e : X%2=1) :
    foot z (X+1) y=pt ((X+1)/2) y (z-X/2-1) := by
  apply extCell <;> simp [foot] <;> omega

theorem neighbor (z X y : ℤ) : Step (foot z X y) (foot z (X+1) y) := by
  by_cases e : X%2=0
  · rw [even _ _ _ e]; simp [foot,step_delta]; decide
  rw [odd _ _ _ (by omega)]
  simp [foot,step_delta]
  decide

theorem skip (z X y : ℤ) : Step (foot z X y) (foot z (X+2) y) := by
  rw [show foot z (X+2) y=pt ((X+1)/2+1) y (z-X/2-1) by
    apply extCell <;> simp [foot] <;> omega]
  simp [foot,step_delta]
  decide

def offset (d : Bool) : ℤ := if d then 3 else 1

theorem crossing (z X y : ℤ) (e : X%2=1) (d : Bool) :
    Step (foot z X y) (foot (z+2) (X+offset d) y) := by
  cases d
  · rw [show foot (z+2) (X+offset false) y=pt ((X+1)/2) y (z-X/2+1) by
      apply extCell <;> simp [foot,offset] <;> omega]
    simp [foot,step_delta]
    decide
  rw [show foot (z+2) (X+offset true) y=pt ((X+1)/2+1) y (z-X/2) by
    apply extCell <;> simp [foot,offset] <;> omega]
  simp [foot,step_delta]
  decide

end HP3D.Profile.Runs.Skew
