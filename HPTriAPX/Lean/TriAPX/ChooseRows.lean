module
public import TriAPX.ChooseFrame

/-! Exact cell spacing and row lifts, with a common timing
allowance for every row. The floor has lift zero. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions)

def step := P.M/100
def cells := 10000*((P.N : ℤ)+2)-1
def lift (i : ℕ) := 6*((P.q : ℤ)+1-i)*P.m
def height (i : ℕ) := -2*P.M-(20+(i : ℤ))*P.T

theorem grid : P.M = 100*P.step ∧ 4 ∣ P.step ∧ 0 < P.step := by
  have d : 400 ∣ P.M := by
    rw [P.conversion]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  obtain ⟨x,h⟩ := d
  have := P.buffer
  unfold step
  refine ⟨by omega,⟨x,by omega⟩,by omega⟩

theorem cellCount : 0 ≤ P.cells ∧ P.cells < 10^5*((P.q : ℤ)+1) ∧
    (P.cells+1)*P.step = P.Z := by
  have := P.counts
  have := P.columns
  unfold cells Z
  refine ⟨by omega,by omega,?_⟩
  rw [P.grid.1]
  ring

theorem liftBound {i : ℕ} (h : i ≤ P.q+1) :
    0 ≤ P.lift i ∧ P.lift i ≤ 6*((P.q : ℤ)+1)*P.m := by
  have := P.localMin
  have := P.sizes
  exact ⟨mul_nonneg (by omega) (by omega),mul_le_mul_of_nonneg_right (by omega) (by omega)⟩

theorem timing {i : ℕ} (h : i ≤ P.q+1) :
    RowScale P.E P.R P.M P.m P.T P.q P.cells (P.lift i) P.D.error :=
  P.rowScale ⟨P.cellCount.1,P.cellCount.2.1.le⟩ (P.liftBound h)

theorem riseGap (i : ℕ) :
    P.height i + P.lift i - (P.height (i+1) + P.lift (i+1)) = 6*P.m+P.T := by
  simp only [height,lift,Nat.cast_add,Nat.cast_one]
  ring

theorem floorLift : P.lift (P.q+1) = 0 := by simp [lift]

theorem budget {i : ℕ} (h : i ≤ P.q+1) :
    100000*(overhead P.q P.T P.cells (P.lift i) P.D.error + 49*P.D.error + 20*P.E) ≤ P.M :=
  (P.timing h).budget (by have := P.frame; omega)

private theorem margins {M m b E e x y j : ℤ}
    (cost : 100000*(y+(2*j+800)*b+100*e+49*e+20*E) ≤ M)
    (pos : 0 < m) (big : 10^6*m ≤ M) (u : 0 < x) (v : x ≤ y) (j0 : 0 ≤ j)
    (b0 : 0 ≤ b) (a : 0 ≤ E) (c : 0 ≤ e) :
    -(4*M) < -2*M-x ∧ -2*M-x < -2*M ∧ -2*M-x+b+2*m < -M := by
  have := mul_le_mul_of_nonneg_right (show 800 ≤ 2*j+800 by omega) b0
  omega

theorem inside {i : ℕ} (h : i ≤ P.q+1) :
    -P.H < P.height i ∧ P.height i < -2*P.M ∧ P.height i+P.lift i+2*P.m < -P.M := by
  have := P.sizes
  have := P.localMin
  have := P.buffer
  have t := P.budget h
  have := P.liftBound h
  have u := mul_le_mul_of_nonneg_right (show 20+(i : ℤ) ≤ 30+P.q by omega) P.sizes.1.le
  have z := mul_pos (show 0 < 20+(i : ℤ) by omega) P.sizes.1
  have v := (P.timing h).huge (by have := P.frame; omega)
  exact margins t (by omega) v z u P.cellCount.1 (P.liftBound h).1 (by omega) (by omega)

end TriAPX.Patch.Dimensions
