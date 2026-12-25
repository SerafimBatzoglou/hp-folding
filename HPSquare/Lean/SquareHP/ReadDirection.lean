module

public import SquareHP.Discards
import Mathlib.Tactic.Linarith

/-! Express the ideal straightening in the decoder's axes. -/
@[expose] public section
namespace SquareHP

theorem shift_twice (p v : Site) (a b : ℤ) :
    shift (shift p v a) v b = shift p v (a+b) := by
  simp [shift,add_mul,add_assoc]

namespace Wall.Chart
variable (A : Chart)

def direction (v : Site) : Site :=
  let u := inward A.sign.1 v.1
  let w := inward A.sign.2 v.2
  if A.swap then (w,-u) else (u,-w)

theorem direction_unit {v : Site} (h : v ∈ dirs) : A.direction v ∈ dirs := by
  simp only [dirs,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;>
    simp [direction,inward,dirs] <;> split_ifs <;> simp

theorem locate_shift (Z : ℤ) (p v : Site) (b : ℤ) :
    A.locate Z (shift p v b) = shift (A.locate Z p) (A.direction v) b := by
  simp only [locate,map,direction,inward,shift,Prod.ext_iff]
  split_ifs <;> simp only [mul_neg] <;> omega

end Wall.Chart

namespace Rails.Size.Plan
variable (P : Plan) (f : Fold P.word)

def vector (j : ℕ) := (P.reader f).direction (P.axisAt f j)
def straighten (j k : ℕ) := shift (P.center f j) (P.vector f j) (P.nominal j k)

theorem straighten_succ {j k : ℕ} (le : j ≤ k) :
    P.straighten f j (k+1) = shift (P.straighten f j k) (P.vector f j) (P.spanZ k) := by
  unfold straighten nominal
  rw [Finset.sum_Ico_succ_top le,shift_twice]

theorem drift_le_wall (S : P.Scaled) : P.drift ≤ P.wallMargin := by
  have a := P.drift_limit.2.1
  have b := P.S_lower
  have c : (P.S:ℤ) ≤ 5*P.size.K*P.wallMargin := S.wall_precise.round.2.2.1
  apply le_of_mul_le_mul_left _ (show 0 < P.size.K by have := P.size.large_K; omega)
  linarith only [a,b,c]

theorem within (S : P.Scaled) {j k : ℕ} (short : k ≤ j+30)
    (err : supDist (P.origin f 10 k) (shift (P.origin f 10 j) (P.axisAt f j) (P.nominal j k)) ≤
      ((k:ℤ)-j)*P.drift) :
    supDist (P.center f k) (P.straighten f j k) ≤ 30*P.wallMargin := by
  have a := mul_le_mul_of_nonneg_right (show (k:ℤ)-j ≤ 30 by omega) P.drift_limit.1
  have := P.drift_le_wall S
  unfold straighten center vector
  rw [← Wall.Chart.locate_shift,Wall.Chart.locate_sup]
  omega

end Rails.Size.Plan
end SquareHP
