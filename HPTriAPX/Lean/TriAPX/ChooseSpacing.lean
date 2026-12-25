module
public import TriAPX.Dimensions

/-! A closed choice of T in place of doubling. The large radius
is a multiple of T whose multiplier is independent of T. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions)

def factor := 10^30*((P.q : ℤ)+1)^7
def allow := ((P.g : ℤ)+1)*(P.E+P.D.error+1)+P.K
def T := 10^12*(P.allow+P.D.error*P.factor)
def m := 10^6*((P.q : ℤ)+1)*P.T
def M := P.factor*P.T

theorem conversion : P.M = 10^24*((P.q : ℤ)+1)^6*P.m := by
  unfold M factor m
  ring

theorem multiplier : 10^30 ≤ P.factor :=
  le_mul_of_one_le_right (by decide) (one_le_pow₀ (by omega))

theorem allowance : P.E+P.D.error+1 ≤ P.allow ∧
    ((P.g : ℤ)+1)*P.E ≤ P.allow := by
  have := P.frame
  have := P.localMin
  have := le_mul_of_one_le_left (show 0 ≤ P.E+P.D.error+1 by omega)
    (show (1 : ℤ) ≤ (P.g : ℤ)+1 by omega)
  have := mul_le_mul_of_nonneg_left (show P.E ≤ P.E+P.D.error+1 by omega)
    (show (0 : ℤ) ≤ (P.g : ℤ)+1 by omega)
  unfold allow
  omega

theorem spacing : 10^6*P.allow < P.T ∧
    10^12*(P.D.error*P.factor) ≤ P.T ∧
    10^12*(P.E+P.D.error+1) ≤ P.T ∧
    1000000*((P.g : ℤ)+1)*P.E ≤ P.T := by
  have := P.allowance
  have := P.frame
  have := P.localMin
  have := P.multiplier
  have : 0 ≤ P.D.error*P.factor := mul_nonneg (by omega) (by omega)
  unfold T
  rw [mul_assoc 1000000]
  omega

theorem divisible : 100 ∣ P.T ∧ 10^8*((P.q : ℤ)+1) ∣ P.m := by
  have t : 100 ∣ P.T := by unfold T; exact dvd_mul_of_dvd_left (by decide) _
  refine ⟨t,?_⟩
  obtain ⟨x,h⟩ := t
  exact ⟨x,by rw [m,h]; ring⟩

theorem sizes : 0 < P.T ∧ 10^18*P.D.error ≤ P.m ∧ P.m ≤ P.M := by
  have := P.frame
  have := P.localMin
  have := P.spacing
  have p : 0 < P.T := by omega
  have : 10^6*P.T ≤ P.m := by
    unfold m
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left p.le (by omega)) (by decide)
  have u : 1 ≤ 10^24*((P.q : ℤ)+1)^6 :=
    one_le_mul_of_one_le_of_one_le (by decide) (one_le_pow₀ (by omega))
  rw [P.conversion]
  exact ⟨p,by omega,le_mul_of_one_le_left (by omega) u⟩

theorem root : 10^5 * ceilRoot (P.D.error*P.M) < P.T := by
  have a := P.localMin
  obtain ⟨t,h,u⟩ := P.sizes
  have r := Scale.of_size a (h.trans u)
  have b := r.lower
  have c := r.sizes
  have e := mul_le_mul_of_nonneg_right P.spacing.2.1 t.le
  rw [mul_assoc (10^12 : ℤ),mul_assoc P.D.error,←M] at e
  let d := ceilRoot (P.D.error*P.M)
  have v : d^2 ≤ (2*(d-1))^2 := (sq_le_sq₀ (by unfold d; omega) (by unfold d; omega)).mpr
    (by unfold d; omega)
  change 10^5*d < P.T
  by_contra! bad
  have y := (sq_le_sq₀ t.le (t.le.trans bad)).mpr bad
  change (d-1)^2 < _ at b
  linarith only [v,b,e,y,sq_nonneg d]

end TriAPX.Patch.Dimensions
