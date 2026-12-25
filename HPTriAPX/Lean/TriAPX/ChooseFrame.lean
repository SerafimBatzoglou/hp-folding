module
public import TriAPX.ChooseSpacing

/-! Reserve exactly the rectangle of Section 8. The area enters the
large frame radius so the omitted sites fit the Section 5 budget. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
open Slots
variable (P : Dimensions)

def Z := 100*((P.N : ℤ)+2)*P.M
def west := (100+20*(P.q : ℤ))*P.M
def east := P.Z+P.west
def H := 4*P.M
def area := P.H*(P.east+P.west+1)
def R := 10^30*(P.E+P.area)

theorem buffer : 0 < P.K ∧ P.K ≤ P.E ∧ P.E ≤ P.T ∧ P.D.error ≤ P.T ∧ P.T ≤ P.M := by
  have := P.frame
  have := P.localMin
  have := P.spacing
  have a := mul_le_mul_of_nonneg_right P.multiplier P.sizes.1.le
  unfold M
  omega

theorem distances : 100*P.M ≤ P.west ∧ 200*P.M ≤ P.Z ∧ P.west ≤ P.east := by
  have t := P.buffer
  have a : 100*P.M ≤ P.west :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have b : 200*P.M ≤ P.Z :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  unfold east
  omega

theorem rectangle : P.east+P.west+1 ≤ P.area ∧ P.H ≤ P.area := by
  have := P.buffer
  have := P.distances
  have z : 1 ≤ P.H := by unfold H; omega
  exact ⟨le_mul_of_one_le_left (by omega) z,le_mul_of_one_le_right (by omega) (by omega)⟩

theorem radius : 10^30*P.E ≤ P.R ∧ P.R%2 = 0 ∧ 10000*P.east < P.R ∧
    10000*P.H < P.R ∧ 10*P.area ≤ P.E*P.R ∧ 40000*P.M ≤ P.R := by
  have := P.frame
  have := P.buffer
  have := P.distances
  have := P.rectangle
  have h : 10*P.R ≤ P.E*P.R :=
    mul_le_mul_of_nonneg_right (by omega) (by unfold R; omega)
  unfold R H at *
  omega

def frameScale : GuardScale P.k where
  B₀ := P.B
  R := P.R
  live := by unfold k; have := P.live; omega
  reserve := P.reserve
  huge := P.radius.1

def window : P.frameScale.Window := by
  have := P.radius
  have := P.buffer
  have := P.distances
  have h : 2 ≤ P.H ∧ P.H%2 = 0 := by unfold H; omega
  refine {
    m := P.R/2
    l := P.R/2-P.west
    b := P.R/2+P.east
    H := P.H
    mid := ?_
    west := ?_
    east := ?_
    before := ?_
    after := ?_
    even := h.2
    high := h.1
    low := P.radius.2.2.2.1
    space := ?_ }
  · change 2*(P.R/2) = P.R; omega
  · change _ < P.R; omega
  · change _ < P.R; omega
  · change _ < P.R/2-2*P.K; omega
  · change P.R/2+2*P.K < _; omega
  rw [show P.R/2+P.east-(P.R/2-P.west)+1 = P.east+P.west+1 by omega]
  exact P.radius.2.2.2.2.1

theorem floorScale : FloorScale P.E P.R P.M P.m P.T P.q :=
  ⟨by have := P.counts; omega,P.buffer.2.2.1,rfl,P.sizes.2.2,P.radius.2.2.2.2.2⟩

theorem rowScale {j b : ℤ} (cells : 0 ≤ j ∧ j ≤ 10^5*((P.q : ℤ)+1))
    (lift : 0 ≤ b ∧ b ≤ 6*((P.q : ℤ)+1)*P.m) :
    RowScale P.E P.R P.M P.m P.T P.q j b P.D.error :=
  ⟨P.floorScale,P.conversion,⟨by have := P.localMin; omega,P.buffer.2.2.2.1⟩,cells,lift⟩

end TriAPX.Patch.Dimensions
