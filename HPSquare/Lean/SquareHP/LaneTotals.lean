module

public import SquareHP.LaneIntervals

/-! Exact group and joint sums. Marks in a joint retain the original
    block number on all rows, even when a different label is drawn. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) (r : ℕ) {j : ℕ}

theorem group_width (j : ℕ) : P.endRank 10 j = P.startRank 10 j+41 := by
  unfold startRank endRank place slot
  rw [show P.size.pitch 10 = 3 by rfl]
  omega

theorem joint_width (j : ℕ) : P.startRank 10 (j+1) = P.endRank 10 j+58 := by
  rw [P.stride,P.group_width]
  rfl

theorem joined (j : ℕ) : P.endRank 10 j = P.place 10 (10+33*(j+1)) := by
  unfold endRank
  rw [show 43+33*j = 10+33*(j+1) by omega]

theorem group_sum (hj : j < P.size.groups) :
    ∑ x ∈ Finset.Ico (P.startRank 10 j) (P.endRank 10 j), P.listStep 10 r x =
      2*P.activation 10 r j+118*39 := by
  have b := sum_pair (P.listStep 10 r)
    (show P.startRank 10 j ≤ P.place 10 (31+33*j) from
       P.place_lt 10 (show 29+33*j < 31+33*j by omega))
    (P.place_lt 10 (show 31+33*j < 33+33*j by omega))
    (show P.place 10 (33+33*j) < P.endRank 10 j from
       P.place_lt 10 (show 33+33*j < 43+33*j by omega))
    (fun _ => P.group_plain r (l := 10) (j := j) hj)
  have u : P.listStep 10 r (P.place 10 (31+33*j)) = P.activation 10 r j :=
    (P.list_active 10 r (j := j) hj).1
  have v : P.listStep 10 r (P.place 10 (33+33*j)) = P.activation 10 r j :=
    (P.list_active 10 r (j := j) hj).2
  rw [b,u,v,P.group_width]
  omega

def marks (j : ℕ) :=
  P.size.codeLength r j 0 + P.size.codeLength r j 1 +
  P.size.codeLength r j 2 + P.size.codeLength r j 3

def jointLength (j : ℕ) :=
  P.movement 10 (j+1) false + P.movement 10 (j+1) true + P.marks r (j+1) + 118*52

theorem joint_full (l : ℕ) {k : ℕ} (hj : k ≤ P.size.countF l) :
    ∑ x ∈ Finset.Ico (P.place l (10+33*k)) (P.startRank l k), P.listStep l r x =
      P.movement l k false + P.movement l k true + P.marks r k +
        118*(P.startRank l k-P.place l (10+33*k)-6) := by
  have b := sum_six (P.listStep l r)
    (le_refl (P.place l (10+33*k)))
    (P.place_lt l (show 10+33*k < number k 0 by unfold number; omega))
    (P.place_lt l (show number k 0 < number k 1 by unfold number; omega))
    (P.place_lt l (show number k 1 < number k 2 by unfold number; omega))
    (P.place_lt l (show number k 2 < number k 3 by unfold number; omega))
    (P.place_lt l (show number k 3 < 29+33*k by unfold number; omega))
    (show P.place l (29+33*k) < P.startRank l k from Nat.lt_succ_self _)
  have q := P.list_move l r (j := k) hj
  have c (u : ℕ) (hu : u ≤ 3) :
      P.listStep l r (P.place l (number k u)) = P.size.codeLength r k u :=
    P.list_code l r hj hu
  have mo : P.listStep l r (P.place l (10+33*k)) = P.movement l k false := q.1
  have me : P.listStep l r (P.place l (29+33*k)) = P.movement l k true := q.2
  rw [b,mo,me,c 0 (by decide),c 1 (by decide),c 2 (by decide),c 3 le_rfl]
  · unfold marks
    omega
  intro y h₁ h₂ u v w t r s
  apply P.joint_plain _ h₁ h₂ u _ s
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> assumption

theorem joint_sum (hj : j+1 ≤ P.size.groups) :
    ∑ x ∈ Finset.Ico (P.endRank 10 j) (P.startRank 10 (j+1)), P.listStep 10 r x =
      P.jointLength r j := by
  have width := P.joint_width j
  rw [P.joined] at width ⊢
  unfold jointLength
  rw [P.joint_full r 10 hj,width,Nat.add_sub_cancel_left]

end SquareHP.Rails.Size.Plan
