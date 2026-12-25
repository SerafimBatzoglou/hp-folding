module

public import SquareHP.RailClock

/-! The nominal parameters 500, 900, S/Z minus 900 and S/Z minus 500
    describe the origins on either rail, in either traversal order. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) {l j a b : ℕ}

theorem station_range (j : ℕ) :
    500*(P.Z:ℤ) ≤ P.station j ∧ P.station j ≤ (P.S:ℤ)-500*P.Z := by
  have := P.S_eq
  unfold station
  split_ifs <;> omega

theorem station_rev (hj : j < 4) : P.station (3-j) = (P.S:ℤ) - P.station j := by
  unfold station
  split_ifs <;> omega

theorem rail_bills (rail : l ≠ 10) :
    P.firstSpan l = 300*P.Z + 5*P.size.wNat + 118*(29*P.size.mobile-6) ∧
    P.flight l 0 = 400*P.Z + 5*P.size.wNat + 118*(33*P.size.mobile-6) ∧
    P.flight l 1 = P.FZ+2200*P.Z + 5*P.size.wNat + 118*(33*P.size.mobile-6) ∧
    P.flight l 2 = 400*P.Z + 5*P.size.wNat + 118*(33*P.size.mobile-6) := by
  simp [firstSpan,flight,movement,FZ,pitch,rail]
  omega

theorem anchor_offsets (h : Program.Block l) (rail : l ≠ 10) (hj : j < 4) :
    P.station j - 200*P.Z - 26*P.size.wNat ≤ (P.originTime l j:ℤ)-P.beginCore l ∧
    (P.originTime l j:ℤ)-P.beginCore l ≤ P.station j - 200*P.Z + 16*P.size.wNat := by
  have n : P.size.countF l = 4 := ite_eq_right rail
  have e := P.first_time h rail
  have x : P.originTime l 1 = P.originTime l 0 + P.flight l 0 :=
    P.origin_next h (j := 0) (by omega)
  have y : P.originTime l 2 = P.originTime l 1 + P.flight l 1 :=
    P.origin_next h (j := 1) (by omega)
  have z : P.originTime l 3 = P.originTime l 2 + P.flight l 2 :=
    P.origin_next h (j := 2) (by omega)
  have m := P.rail_bills rail
  have r := P.S_eq
  have u := P.size.weight_margin
  have := P.size.lower
  unfold ordinaryMass largest guards anchor at u
  unfold anchor at r
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;>
    simp [station] <;> omega

namespace RailClock
variable {P} (C : P.RailClock l a b)
include C

theorem anchor (H : P.Scaled) (hj : j < 4) :
    P.station j + P.liftZ l ≤ (P.originTime l j:ℤ)-a ∧
    (P.originTime l j:ℤ)-a ≤ P.station j + P.liftZ l + 3*P.wallMargin := by
  have := P.anchor_offsets C.block C.rail hj
  have := H.wall_size
  have := P.size.weight_margin
  have := P.link_bounds C.block C.rail
  have := C.left
  omega

theorem bounds (H : P.Scaled) (hj : j < 4) : a < P.originTime l j ∧ P.originTime l j < b := by
  have := C.anchor H hj
  have := C.total H
  have := P.station_range j
  have z : (0:ℤ) < P.Z := by unfold Z; omega
  have lft : 25*(P.Z:ℤ) ≤ P.liftZ l := by unfold liftZ; split <;> omega
  have u := P.anchor_offsets C.block C.rail hj
  have k := C.right
  have m := P.core_time C.block C.rail
  have := P.link_bounds C.block C.rail
  omega

end RailClock
end SquareHP.Rails.Size.Plan
