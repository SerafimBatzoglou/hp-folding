module

public import SquareHP.BoardBands

/-! Carry the nominal anchor offsets proved for the word to the
    actual occupied sites of a straight rail, with exact endpoints. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) {l j : ℕ}

def railShift (l : ℕ) : ℤ := 200*P.Z-(P.axisX l (P.size.guards/2):ℤ)

theorem axis_clock (h : Program.Block l) {a b : ℕ} (le : a ≤ b) (len : b < P.size.width l) :
    (P.axisX l b:ℤ)-P.axisX l a = (P.centralTime l b:ℤ)-P.centralTime l a := by
  rw [P.central_elapsed h le len,P.read h (show 2 ≤ 4 by decide),P.axis_sum l le]
  omega

theorem rail_order (rail : l ≠ 10) : P.size.guards/2 < P.finish l := by
  rw [P.core_end rail]
  have := P.size.lower
  unfold anchor
  omega

theorem rail_ends (rail : l ≠ 10) :
    P.railShift l+P.axisX l (P.size.guards/2) = 200*(P.Z:ℤ) ∧
    P.railShift l+P.axisX l (P.finish l) = (P.S:ℤ)-200*P.Z := by
  have e := P.same_core rail
  rw [coreSteps,← P.core_end rail] at e
  rw [P.axis_sum l (P.rail_order rail).le]
  unfold railShift
  omega

theorem rail_center (h : Program.Block l) (rail : l ≠ 10) (v : j < P.size.countF l) :
    P.station j - 26*P.size.wNat ≤ P.railShift l+P.centerX l j ∧
    P.railShift l+P.centerX l j ≤ P.station j + 16*P.size.wNat := by
  have n : P.size.countF l = 4 := ite_eq_right rail
  have a := P.anchor_offsets h rail (show j < 4 by omega)
  have u := P.limits h v
  have w := P.axis_clock h (a := P.size.guards/2) (b := P.startRank l j)
    (by unfold startRank; omega) (by omega)
  unfold originTime beginCore at a
  unfold railShift centerX
  omega

end SquareHP.Rails.Size.Plan
