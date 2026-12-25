module

public import SquareHP.LaneTotals

/-! Sum the actual printed spacers on a consecutive run of mobile
    groups, from its first H through its last H in rank order. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) (r j n : ℕ)

theorem span_width :
    P.endRank 10 (j+n) = P.startRank 10 j+41+99*n := by
  induction n with
  | zero => exact P.group_width j
  | succ n ih =>
    rw [← Nat.add_assoc,P.group_width,P.joint_width,ih]
    omega

def laneLength :=
  ∑ x ∈ Finset.Ico (P.startRank 10 j) (P.endRank 10 (j+n)), P.program.intra (10+r) x

theorem lane_sum (hr : r ≤ 4) (valid : j+n < P.size.groups) :
    P.laneLength r j n =
      (∑ g ∈ Finset.range (n+1), (2*P.activation 10 r (j+g)+118*39)) +
      (∑ g ∈ Finset.range n, P.jointLength r (j+g)) := by
  unfold laneLength
  rw [P.read mobileBlock hr]
  induction n with
  | zero =>
    rw [Nat.add_zero,P.group_sum r (j := j) valid]
    simp
  | succ n ih =>
    have a := P.span_width j n
    have b := P.joint_width (j+n)
    have c := P.group_width (j+n+1)
    rw [← Nat.add_assoc j n 1,
      ← Finset.sum_Ico_consecutive _ (show P.startRank 10 j ≤ P.startRank 10 (j+n+1) by omega)
        (show P.startRank 10 (j+n+1) ≤ P.endRank 10 (j+n+1) by omega),
      ← Finset.sum_Ico_consecutive _ (show P.startRank 10 j ≤ P.endRank 10 (j+n) by omega)
        (show P.endRank 10 (j+n) ≤ P.startRank 10 (j+n+1) by omega),
      ih (by omega),P.joint_sum r (by omega),P.group_sum r (by omega),
      Finset.sum_range_succ (n := n.succ),Finset.sum_range_succ (n := n) (f := fun g => P.jointLength r (j+g))]
    rw [Nat.succ_eq_add_one,← Nat.add_assoc j n 1]
    omega

end SquareHP.Rails.Size.Plan
