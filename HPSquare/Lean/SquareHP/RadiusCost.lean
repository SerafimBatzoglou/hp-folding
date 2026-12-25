module

public import SquareHP.LaneSpan

/-! Split off every length that stays put under a change of label.
    The fixed part includes the four numbered marks in each joint. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
open Strip
variable (P : Plan) (row : ℕ)

def fixedGroup : ℤ :=
  118*39 + 2*(if row = 2 then 118 else if row = 1 ∨ row = 3 then
    118+2*(P.rise:ℤ)+2 else 4+2*(P.rise:ℤ)-118)

def fixedJoint (j : ℕ) : ℤ := 4*(P.size.wNat:ℤ) + P.marks row (j+1) + 118*52

theorem group_cost (j : ℕ) :
    ((2*P.activation 10 row j+118*39:ℕ):ℤ) =
      P.fixedGroup row + loadTerm row (P.z 10 j) := by
  have := P.size.big
  unfold fixedGroup loadTerm activation rise
  split_ifs <;> first | omega | (push_cast; omega)

theorem joint_cost {j : ℕ} (h : P.internal j) :
    (P.jointLength row j:ℤ) = P.fixedJoint row j + ((P.z 10 j:ℤ) + P.z 10 (j+1)) := by
  rw [jointLength,h]
  unfold fixedJoint
  omega

def stable (j : ℕ) :=
  (∑ _g ∈ Finset.range 5, P.fixedGroup row) +
  (∑ g ∈ Finset.range 4, P.fixedJoint row (j+g))

def costAt (j : ℕ) (r : ℕ → ℤ) :=
  (∑ g ∈ Finset.range 5, (P.fixedGroup row + loadTerm row (r g))) +
  (∑ g ∈ Finset.range 4, (P.fixedJoint row (j+g) + (r g+r (g+1))))

theorem token_cost (j : ℕ) (Z L t : ℤ) :
    P.costAt row j (tokenRad Z L t) = P.stable row j + tokenCharge Z L t row := by
  unfold costAt stable tokenCharge
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

theorem print_cost {j : ℕ} {r : ℕ → ℤ} (hr : row ≤ 4) (valid : j+4 < P.size.groups)
    (rad : ∀ g, g < 5 → (P.z 10 (j+g):ℤ) = r g)
    (moves : ∀ g, g < 4 → P.internal (j+g)) :
    (P.laneLength row j 4:ℤ) = P.costAt row j r := by
  rw [P.lane_sum row j 4 hr valid,Nat.cast_add,Nat.cast_sum,Nat.cast_sum,costAt]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro g h
    rw [P.group_cost,rad g (Finset.mem_range.mp h)]
  apply Finset.sum_congr rfl
  intro g h
  have u := Finset.mem_range.mp h
  rw [P.joint_cost row (moves g u),Nat.add_assoc j g 1,rad g (by omega),rad (g+1) (by omega)]

end SquareHP.Rails.Size.Plan
