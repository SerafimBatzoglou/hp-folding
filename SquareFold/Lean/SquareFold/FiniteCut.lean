module

public import SquareFold.Large

/-! The paper's two general inequalities at an exact integer score.
An integer test handles the first few possible b's. A cubic with
nonnegative coefficients covers the entire tail in one step. -/
@[expose] public section
namespace SquareFold.Middle

def j (m N L T b a : ℤ) := N*L + 2*m - T*b - (T-2*b)*a
def v (L T b a : ℤ) := 2*(L+2*b-T)*a - 4*b^2

structure Possible (m N L T b a u : ℤ) : Prop where
  left : 96*j m N L T b a ≤ 448*u-7*u^2
  right : v L T b a ≤ 4*u
  nonneg : 0 ≤ u

variable {m N L T b a u : ℤ}

theorem Possible.limit (h : Possible m N L T b a u) :
    j m N L T b a ≤ 74 := by
  have := h.left
  have r : 96*j m N L T b a ≤ 7168 := by linarith only [this,sq_nonneg (u-32)]
  omega

theorem Possible.joint (h : Possible m N L T b a u) :
    96*(3*j m N L T b a+v L T b a) ≤ 3*(576*u-7*u^2) := by
  linarith only [h.left,h.right]

/-- The integer maximum is at 41. If the lower bound on u is larger,
the best remaining value occurs at the first admissible integer. -/
def best (D : ℤ) := max 41 ((D+3)/4)

theorem peak {D : ℤ} (h : D ≤ 4*u) :
    576*u-7*u^2 ≤ 576*best D - 7*(best D)^2 := by
  let x := best D
  by_cases e : u ≤ 41
  · have eq : best D = 41 := by unfold best; omega
    rw [eq]
    linarith only [mul_nonneg (show 0 ≤ 41-u by omega) (show 0 ≤ 576-7*(41+u) by omega)]
  have l : 41 ≤ x ∧ x ≤ u := by unfold x best; omega
  change _ ≤ 576*x - 7*x^2
  linarith only [mul_nonneg (show 0 ≤ u-x by omega) (show 0 ≤ 7*(u+x)-576 by omega)]

def least (m N L T b : ℤ) := (N*L+2*m-T*b-75)/(T-2*b)+1

def atCount (m N L T b : ℤ) : Bool :=
  let x := least m N L T b
  let y := best (v L T b x)
  decide (0 < T-2*b ∧ 3*(576*y-7*y^2) < 96*(3*j m N L T b x + v L T b x))

theorem atCount_excludes (base : L ≤ 2*b) (size : 5*T ≤ 7*L) (_pos : 0 < L)
    (test : atCount m N L T b = true) (h : Possible m N L T b a u) : False := by
  simp only [atCount,decide_eq_true_eq] at test
  let x := least m N L T b
  have l : x ≤ a := by
    have lim := h.limit
    unfold j at lim
    unfold x least
    apply Int.add_one_le_of_lt
    rw [Int.ediv_lt_iff_lt_mul test.1,mul_comm a]
    omega
  have mono : v L T b x ≤ v L T b a := by
    unfold v
    linarith only [mul_le_mul_of_nonneg_left l (show 0 ≤ 2*(L+2*b-T) by omega)]
  have slope : 3*j m N L T b x+v L T b x ≤ 3*j m N L T b a+v L T b a := by
    have coeff : 0 ≤ 2*(L+2*b-T)-3*(T-2*b) := by omega
    unfold j v
    linarith only [mul_nonneg coeff (sub_nonneg.mpr l)]
  have top := peak (mono.trans h.right)
  exact (not_lt.mpr ((mul_le_mul_of_nonneg_left slope (by decide : (0:ℤ) ≤ 96)).trans
    (h.joint.trans (mul_le_mul_of_nonneg_left top (by decide : (0:ℤ) ≤ 3))))) test.2

def F (m N L T s : ℤ) :=
  (2*(N*L+2*m-124)-T*s)*(L+s-T)-s^2*(T-s)

def H (m N L T s : ℤ) :=
  2*(N*L+2*m-124)-T*(L+2*s-T)+3*s^2-2*s*T

def beyond (m N L T s : ℤ) : Bool :=
  decide (0 ≤ F m N L T s ∧ 0 ≤ H m N L T s ∧ 0 ≤ 3*s-2*T)

theorem beyond_nonneg {s z : ℤ} (test : beyond m N L T s)
    (le : s ≤ z) : 0 ≤ F m N L T z := by
  simp only [beyond,decide_eq_true_eq] at test
  let k := z-s
  have kp : 0 ≤ k := by unfold k; omega
  have eq : F m N L T z = F m N L T s + H m N L T s*k + (3*s-2*T)*k^2 + k^3 := by
    unfold k F H
    ring
  rw [eq]
  exact add_nonneg (add_nonneg (add_nonneg test.1 (mul_nonneg test.2.1 kp))
    (mul_nonneg test.2.2 (sq_nonneg _))) (pow_nonneg kp _)

theorem negative (base : L ≤ 2*b) (size : 5*T ≤ 7*L) (pos : 0 < L)
    (dpos : 0 ≤ T-2*b) (h : Possible m N L T b a u) : F m N L T (2*b) < 0 := by
  let A := 2*(L+2*b-T)
  let d := T-2*b
  have eq : F m N L T (2*b) = A*(j m N L T b a-124)+d*v L T b a := by
    unfold A d F j v
    ring
  have bound : 3*(j m N L T b a-124)+4*u < 0 := by
    linarith only [h.left,sq_nonneg (7*u-288)]
  have apos : 0 < A := by unfold A; omega
  have coeff : 3*d ≤ A := by unfold d A; omega
  have right : d*v L T b a ≤ d*(4*u) := mul_le_mul_of_nonneg_left h.right dpos
  rw [eq]
  linarith only [mul_neg_of_pos_of_neg apos bound,right,mul_le_mul_of_nonneg_right coeff h.nonneg]

structure Regular (m N L T : ℤ) : Prop where
  count : 38 ≤ m
  positive : 0 < L
  size : 5*T ≤ 7*L
  area : T^2 ≤ 2*N*L

theorem gap_pos (ok : Regular m N L T) (order : b ≤ a)
    (h : Possible m N L T b a u) : 0 ≤ T-2*b := by
  by_contra bad
  have adj := mul_nonneg (show 0 ≤ 2*b-T by omega) (sub_nonneg.mpr order)
  have lim := h.limit
  unfold j at lim
  linarith only [lim,adj,ok.count,ok.area,sq_nonneg (T-2*b)]

def screen (m N L T : ℤ) : ℕ → ℤ → Bool
  | 0, x => beyond m N L T (2*x)
  | k+1,x => beyond m N L T (2*x) ||
      (atCount m N L T x && screen m N L T k (x+1))

theorem screen_excludes (ok : Regular m N L T) (order : b ≤ a)
    (h : Possible m N L T b a u) {x : ℤ} {k : ℕ} (lo : L ≤ 2*x) (hi : x ≤ b)
    (test : screen m N L T k x = true) : False := by
  have neg := negative (show L ≤ 2*b by omega) ok.size ok.positive (gap_pos ok order h) h
  induction k generalizing x with
  | zero =>
    exact neg.not_ge (beyond_nonneg test (by omega))
  | succ k ih =>
    rw [screen,Bool.or_eq_true,Bool.and_eq_true] at test
    rcases test with all|⟨one,more⟩
    · exact neg.not_ge (beyond_nonneg all (by omega))
    rcases hi.eq_or_lt with rfl|lt
    · exact atCount_excludes lo ok.size ok.positive one h
    exact ih (by omega) (by omega) more

end SquareFold.Middle
