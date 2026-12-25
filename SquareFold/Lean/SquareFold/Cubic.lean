module

public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Section 6 and Table 3. Work over the integers. Scale T, A and d by
100, and the final polynomial by 10000. No rounding of real numbers. -/
@[expose] public section
namespace SquareFold.Large

def tau (N L : ℤ) := 100 + 69*(N+L+1)

def cubic (m N L s : ℤ) : ℤ :=
  (200*(N*L+2*m-124) - tau N L*s) * (100*(L+s)-tau N L)
    - 100*s^2*(tau N L-100*s)

/-- These three assignments include both ways to name the two populations. -/
def Pop (m N L : ℤ) : Prop :=
  (N=m ∧ L=m) ∨ (N=m+1 ∧ L=m) ∨ (N=m ∧ L=m+1)

set_option maxHeartbeats 800000 in
theorem table (r k : ℤ) (hr : 0 ≤ r) (hk : 0 ≤ k) (N L : ℤ)
    (cnt : Pop (r+450) N L) : 0 < cubic (r+450) N L (L+k) := by
  rcases cnt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · calc
      _ < 660363650 + 13402961*r + 7423361*k + 46344*r^2 + 41744*r*k + 1046200*k^2
          + 44*r^3 + 44*r^2*k + 2400*r*k^2 + 10000*k^3 := by positivity
      _ = _ := by unfold cubic tau; ring
  · calc
      _ < 22032200 + 10605444*r + 9496244*k + 43288*r^2 + 46288*r*k + 1032400*k^2
          + 44*r^3 + 44*r^2*k + 2400*r*k^2 + 10000*k^3 := by positivity
      _ = _ := by unfold cubic tau; ring
  · calc
      _ < 1295647044 + 16256532*r + 5357244*k + 49532*r^2 + 37288*r*k + 1062400*k^2
          + 44*r^3 + 44*r^2*k + 2400*r*k^2 + 10000*k^3 := by positivity
      _ = _ := by unfold cubic tau; ring

theorem cubic_pos {m N L s : ℤ} (hm : 450 ≤ m) (cnt : Pop m N L)
    (hs : L ≤ s) : 0 < cubic m N L s := by
  have ht := table (m-450) (s-L) (by omega) (by omega) N L (by simpa using cnt)
  simpa using ht

/-- The two upper bounds still hold after the replacement of 2t+1 by
tau/100 in a hypothetical counterexample. J and D are scaled by 100. -/
def J (N L a b T : ℤ) := 100*(N*L+2*a*b) - T*(a+b)
def D (L a b T : ℤ) := 2*a*(100*(L+2*b)-T) - 400*b^2

theorem combine {u m d A j v : ℤ}
    (hu : 0 ≤ u) (hd : 0 ≤ d) (hA : 0 < A) (hda : 3*d ≤ A)
    (hj : 96*j ≤ 100*(-192*m+448*u-7*u^2)) (hv : v ≤ 400*u) :
    A*(j+100*(2*m-124))+d*v < 0 := by
  have jq : 3*(j+100*(2*m-124)) + 400*u < 0 := by
    linarith only [hj, sq_nonneg (7*u-288)]
  have hj' := mul_neg_of_pos_of_neg hA jq
  have hd' := mul_le_mul_of_nonneg_left hv hd
  have hda' := mul_le_mul_of_nonneg_right hda hu
  linarith only [hj',hd',hda']

theorem impossible {m N L a b u : ℤ} (hm : 450 ≤ m) (cnt : Pop m N L)
    (hs : L ≤ 2*b) (hab : b ≤ a) (hu : 0 ≤ u)
    (hj : 96 * J N L a b (tau N L) ≤ 100*(-192*m+448*u-7*u^2))
    (hv : D L a b (tau N L) ≤ 400*u) : False := by
  let T := tau N L
  let d := T-200*b
  let A := 2*(100*L-d)
  have hn : m ≤ N := by unfold Pop at cnt; omega
  have hl : m ≤ L := by unfold Pop at cnt; omega
  have ht : 0 ≤ T ∧ 5*T ≤ 693*m := by unfold T tau; unfold Pop at cnt; omega
  have hd : 0 ≤ d := by
    by_contra h
    have jneg : J N L a b T < 0 := by
      change 96 * J N L a b T ≤ _ at hj
      linarith only [hm,hj,sq_nonneg (u-32)]
    have hp : 0 ≤ (200*b-T)*(a-b) := mul_nonneg (by unfold d at h; omega) (by omega)
    have pp : m*m ≤ N*L := mul_le_mul hn hl (by omega) (by omega)
    have sq := mul_le_mul ht.2 ht.2 (by omega) (by omega)
    unfold J at jneg
    linarith only [jneg,hp,pp,sq,sq_nonneg (T-200*b),sq_pos_of_pos (show 0 < m by omega)]
  have ha : 0 < A := by unfold A d; omega
  have hda : 3*d ≤ A := by unfold A d; omega
  have neg := combine hu hd ha hda hj hv
  have eq : A*(J N L a b (tau N L) + 100*(2*m-124)) + d*D L a b (tau N L) =
      cubic m N L (2*b) := by unfold A d T J D cubic; ring
  rw [eq] at neg
  exact (cubic_pos hm cnt hs).not_ge neg.le

/-- Arithmetic implication of the two drawing bounds, for every size
in the infinite range. Both hypotheses have all denominators cleared. -/
theorem from_bounds {m N L a b u t : ℤ} (hm : 450 ≤ m) (cnt : Pop m N L)
    (hs : L ≤ 2*b) (hab : b ≤ a) (hu : 0 ≤ u)
    (hj : 96*(N*L+2*a*b-(2*t+1)*(a+b)) ≤ -192*m+448*u-7*u^2)
    (hv : 2*a*(L+2*b-(2*t+1))-4*b^2 ≤ 4*u) :
    69*(N+L+1) ≤ 200*t := by
  by_contra h
  have ht : 100*(2*t+1) ≤ tau N L := by unfold tau; omega
  have hl : m ≤ L := by unfold Pop at cnt; omega
  apply impossible hm cnt hs hab hu
  · unfold J
    linarith only [hj,mul_le_mul_of_nonneg_right ht (show 0 ≤ a+b by omega)]
  · unfold D
    linarith only [hv,mul_le_mul_of_nonneg_right ht (show 0 ≤ a by omega)]

end SquareFold.Large
