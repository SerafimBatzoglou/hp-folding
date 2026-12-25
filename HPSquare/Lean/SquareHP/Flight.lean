module

public import SquareHP.BlockTime

/-! Timing of the literal origin indices in the open walk.
    Group retention is irrelevant to these identities. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) {l j : ℕ}

def flight (l j : ℕ) :=
  P.movement l (j+1) false + P.size.wNat + P.movement l (j+1) true +
    118*(33*P.size.pitch l-6)

theorem stride (l j : ℕ) :
    P.startRank l (j+1) = P.startRank l j + 33*P.size.pitch l := by
  unfold startRank place slot
  rw [show 29+33*(j+1) = 29+33*j+33 by omega,Nat.add_mul]
  omega

theorem start_strict (l j : ℕ) : P.startRank l j < P.startRank l (j+1) := by
  rw [P.stride]
  have := P.size.pitch_pos l
  omega

theorem flight_sum (hj : j+1 ≤ P.size.countF l) :
    ∑ x ∈ Finset.Ico (P.startRank l j) (P.startRank l (j+1)), P.listStep l 2 x =
      P.flight l j := by
  have e := P.block_sum hj (show Precedes (29+33*j) (j+1) from .inr (by omega))
  change ∑ x ∈ Finset.Ico (P.startRank l j) (P.startRank l (j+1)), P.listStep l 2 x =
    P.movement l (j+1) false + P.size.wNat + P.movement l (j+1) true +
      118*(P.startRank l (j+1)-P.startRank l j-6) at e
  rw [e,P.stride,Nat.add_sub_cancel_left]
  rfl

theorem valid_origin (h : Program.Block l) (hj : j < P.size.countF l) :
    P.originTime l j < P.word.length := by
  have := P.limits h hj
  exact P.central_valid h (by omega : P.startRank l j < P.size.width l)

theorem origin_next (h : Program.Block l) (hj : j+1 < P.size.countF l) :
    P.originTime l (j+1) = P.originTime l j + P.flight l j := by
  have := P.limits h hj
  have len : P.startRank l (j+1) < P.size.width l := by omega
  unfold originTime
  rw [P.central_elapsed h (P.start_strict l j).le len,P.read h (by decide : 2 ≤ 4),
    P.flight_sum hj.le]

theorem origin_le (f : Fold P.word) (h : Program.Block l) (hj : j+1 < P.size.countF l) :
    Box.dist (P.origin f l j) (P.origin f l (j+1)) ≤ P.flight l j := by
  have e := P.origin_next h hj
  have p := f.time_distance (show P.originTime l j ≤ P.originTime l (j+1) by omega)
    (P.valid_origin h hj)
  rw [show P.originTime l (j+1) - P.originTime l j = P.flight l j by omega] at p
  exact p

end SquareHP.Rails.Size.Plan
