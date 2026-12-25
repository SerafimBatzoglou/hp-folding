module

public import SquareHP.FirstRoad

/-! The first flexible movement after the train has a valid exterior
    cost, including the right turn, even when its sweep is long. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw

private theorem first_bill {g t z f y k : ℤ} {r n : ℕ}
    (pos : 10 < z) (scale : z ≤ k) (hr : r ≤ 4)
    (bound : g-t ≤ 1000*k) (lo : 44*z ≤ f) (hi : y < 100*z)
    (a : g%2 = 0) (b : t%2 = 0) (d : f%2 = 0) (e : y%2 = 0)
    (c : n%2 = 0) (w : (n:ℤ) ≤ 1200*k) :
    let cost := (g-t).toNat + (400*z+(y-f)-4*((r:ℤ)-2)).toNat+n
    cost%2 = 0 ∧ (cost:ℤ) ≤ 8000*k := by
  dsimp only
  omega

namespace Assignment
variable {A : Instance} (P : A.Assignment)

theorem first_small : A.Small P.firstCost 8000 := by
  intro r i
  have b := (P.visit_sweeps A.first_object).1
  have e := A.train_extent
  have a := A.levels_room
  have h := home_range A.first_object
  have q : A.gateL ≤ A.trainE := by
    have l := e.1
    unfold gateL
    unfold trainW at l
    omega
  have g : 2*(A.turnR-A.gateR) = 400*A.s.unitZ := by
    unfold turnR gateR
    omega
  have w : (P.initialSweep:ℤ) ≤ 1200*A.lengthUnit := by
    have k := b.bound
    rw [mul_assoc] at k
    exact k
  unfold firstCost rightCost
  rw [g]
  exact first_bill a.1 A.length_floor i ((sub_le_sub_left q _).trans A.gate_width)
    a.2.1 h.2.1 A.gates.2.2 e.2.2 A.s.frame_level.1 h.2.2 b.even w

end Assignment
end SquareHP.Rails.Instance
