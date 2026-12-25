module

public import SquareHP.CoreTime

/-! The two rails have equal core length. The wall parameter S includes
    exactly thirty exceptional steps in the rail, and neither guard link. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) {l : ℕ}

theorem core_end (rail : l ≠ 10) : P.finish l = P.size.guards/2+P.size.anchor-1 := by
  rw [finish,place,slot,show P.size.countF l = 4 from ite_eq_right rail,
    show P.size.pitch l = P.size.mobile from ite_eq_right rail,P.guard_eq]
  unfold anchor
  omega

theorem core_split (rail : l ≠ 10) :
    ∑ x ∈ P.coreSteps, P.listStep l 2 x =
      P.firstSpan l + P.flight l 0 + P.flight l 1 + P.flight l 2 + P.flight l 3 +
        118*(10*P.size.pitch l-1) := by
  have n : P.size.countF l = 4 := ite_eq_right rail
  have e : P.size.guards/2 ≤ P.startRank l 0 := by rw [P.start_zero]; omega
  have a : P.startRank l 0 < P.startRank l 1 := P.start_strict l 0
  have b : P.startRank l 1 < P.startRank l 2 := P.start_strict l 1
  have c : P.startRank l 2 < P.startRank l 3 := P.start_strict l 2
  have d : P.startRank l 3 < P.startRank l 4 := P.start_strict l 3
  have f := P.finish_step l
  have g := P.tail_sum l
  rw [n] at f g
  have := P.size.pitch_pos l
  unfold coreSteps
  rw [← P.core_end rail,
    ← Finset.sum_Ico_consecutive _ (show P.size.guards/2 ≤ P.startRank l 4 by omega)
      (show P.startRank l 4 ≤ P.finish l by omega),
    g,← Finset.sum_Ico_consecutive _ (show P.size.guards/2 ≤ P.startRank l 3 by omega) d.le,
    ← Finset.sum_Ico_consecutive _ (show P.size.guards/2 ≤ P.startRank l 2 by omega) c.le,
    ← Finset.sum_Ico_consecutive _ (show P.size.guards/2 ≤ P.startRank l 1 by omega) b.le,
    ← Finset.sum_Ico_consecutive _ e a.le,P.initial_sum,
    P.flight_sum (j := 0) (by omega),P.flight_sum (j := 1) (by omega),
    P.flight_sum (j := 2) (by omega),P.flight_sum (j := 3) (by omega)]

theorem rail_time (rail : l ≠ 10) :
    ∑ x ∈ P.coreSteps, P.listStep l 2 x =
      P.FZ + 3600*P.Z + 25*P.size.wNat + 118*(P.size.anchor-31) := by
  rw [P.core_split rail]
  have := P.size.lower
  simp [firstSpan,flight,movement,pitch,rail,anchor,FZ]
  omega

theorem S_eq :
    P.S = P.FZ + 4000*P.Z + 25*P.size.wNat + 118*(P.size.anchor-31) := by
  rw [S,P.rail_time (by decide : 4 ≠ 10)]
  omega

theorem same_core (rail : l ≠ 10) :
    P.S = 400*P.Z + ∑ x ∈ P.coreSteps, P.listStep l 2 x := by
  rw [P.rail_time rail,P.S_eq]
  omega

end SquareHP.Rails.Size.Plan
