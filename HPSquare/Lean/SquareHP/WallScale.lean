module

public import SquareHP.ReachBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The wall error is much smaller than the matching tolerance.
    Only a coarse upper bound on the total frame length is needed. -/
@[expose] public section
namespace SquareHP

namespace Wall
structure Scale (S Z d l : ℤ) : Prop where
  positive : 0 < d
  small : 1000000*d ≤ Z
  size : 4000*Z ≤ S
  offset : 0 ≤ l ∧ 2*l ≤ S
end Wall

namespace Rails.Size.Plan
variable (P : Plan)

def FrameBound : Prop := (P.FZ:ℤ) ≤ 1000*(P.size.m:ℤ)*P.Z

theorem S_lower : 4000*(P.Z:ℤ) ≤ P.S := by
  have := P.S_eq
  omega

theorem S_upper (H : P.Scaled) (T : P.FrameBound) :
    (P.S:ℤ) ≤ 5000*((P.size.m:ℤ)+1)*P.Z := by
  have a := P.S_eq
  have b := (H.precision (le_refl P.Z)).lower
  have c := P.size.weight_margin
  have k : (118*(P.size.anchor-31):ℕ) ≤ P.size.ordinaryMass := by
    unfold ordinaryMass largest
    omega
  have e : (P.S:ℤ) ≤ P.FZ + 4001*(P.Z:ℤ) := by omega
  have u : (0:ℤ) ≤ P.Z := by omega
  have m := mul_nonneg (show (0:ℤ) ≤ P.size.m by omega) u
  unfold FrameBound at T
  linarith only [m,u,T,e]

theorem fine (H : P.Scaled) (T : P.FrameBound) :
    10^30*((P.size.m:ℤ)+1)^6*P.wallMargin ≤ P.Z := by
  let x := (P.size.m:ℤ)+1
  have p : 1 ≤ x := by unfold x; omega
  have k : x^7 ≤ x^20 := pow_le_pow_right₀ p (by decide)
  have d : 0 ≤ P.wallMargin := by have := H.wall_size; omega
  have a := H.wall_size.2.2.2
  have b := P.S_upper H T
  change 4*(10^40*x^20)*P.wallMargin ≤ (P.S:ℤ) at a
  change (P.S:ℤ) ≤ 5000*x*P.Z at b
  have e := mul_le_mul_of_nonneg_right k d
  have f := mul_nonneg (pow_nonneg (show 0 ≤ x by omega) 7) d
  apply le_of_mul_le_mul_left _ (show 0 < 5000*x by omega)
  change 5000*x*(10^30*x^6*P.wallMargin) ≤ _
  linarith only [a,b,e,f]

theorem coarse (H : P.Scaled) (T : P.FrameBound) : 1000000*P.wallMargin ≤ P.Z := by
  have m := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1)
    (show 1 ≤ (P.size.m:ℤ)+1 by omega) 6
  rw [one_pow] at m
  have d : 0 ≤ P.wallMargin := by have := H.wall_size; omega
  have u := mul_le_mul_of_nonneg_right m d
  linarith only [P.fine H T,u,d]

theorem cut_le_wall (H : P.Scaled) {l j : ℕ} (h : Program.Block l) (v : j < P.size.countF l) :
    P.cut l j ≤ P.wallMargin := by
  have a := H.radius h v
  have b := P.S_lower
  have k := P.size.large_K
  exact Int.ediv_le_ediv (by omega) (show (P.z l j:ℤ) ≤ P.S by omega)

end Rails.Size.Plan
end SquareHP
