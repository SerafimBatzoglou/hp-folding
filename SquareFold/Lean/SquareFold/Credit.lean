module

public import SquareFold.Cubic

/-! Sections 4.3--4.4. Arithmetic of marking and opposite insertions. -/
@[expose] public section
namespace SquareFold.Large

/-- In the case 2c ≥ v, use the forced partner exclusion c+d+h ≤ s.
Here e and h are the two long second-only counts. -/
theorem critical {q v w c d e h : ℤ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hw : 0 ≤ w) (hv : c+e ≤ v)
    (exc : 2*(c+d+h) ≤ q+w) (big : v ≤ 2*c) :
    16*(c*h+d*e) ≤ q^2+8*v*w := by
  have h₁ := mul_le_mul_of_nonneg_left exc hc
  have h₂ := mul_le_mul_of_nonneg_left hv hd
  have h₃ := mul_le_mul_of_nonneg_left big hd
  have h₄ := mul_le_mul_of_nonneg_right (show c ≤ v by omega) hw
  linarith only [h₁,h₂,h₃,h₄,sq_nonneg (q-4*c)]

theorem missing {q v w c d e h : ℤ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hh : 0 ≤ h) (hv : c+e ≤ v) (hw : d+h ≤ w)
    (exc : 2*(c+d+h) ≤ q+w) (exd : 2*(d+c+e) ≤ q+v) :
    16*(c*h+d*e) ≤ q^2+8*v*w := by
  by_cases x : v ≤ 2*c
  · exact critical hc hd he (by omega) hv exc x
  by_cases y : w ≤ 2*d
  · have t := critical hd hc hh (by omega) hw exd y
    linarith only [t]
  have h₁ := mul_le_mul_of_nonneg_left hw hc
  have h₂ := mul_le_mul_of_nonneg_left hv hd
  have h₃ := mul_nonneg (show 0 ≤ v-2*c by omega) (show 0 ≤ w-2*d by omega)
  linarith only [h₁,h₂,h₃,sq_nonneg q]

/-- Numerical premises of the one-reading argument. The count inequalities
must come from the actual grouping. The last field is the guaranteed
ordinary bonus less both kinds of opening losses. -/
structure Reading (q G : ℤ) where
  r : ℤ
  s : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  h : ℤ
  hc : 0 ≤ c
  hd : 0 ≤ d
  he : 0 ≤ e
  hh : 0 ≤ h
  vx : c+e ≤ 2*r-q
  vy : d+h ≤ 2*s-q
  forceY : c+d+h ≤ s
  forceX : d+c+e ≤ r
  bonus : r*s + (q-r)*(q-s) - c*h - d*e - (r+s) - ((q-r)+(q-s)) ≤ G

theorem marks {q G : ℤ} (R : Reading q G) : 7*q^2 - 32*q ≤ 16*G := by
  have e := missing (q := q) R.hc R.hd R.he R.hh R.vx R.vy
    (by have := R.forceY; omega) (by have := R.forceX; omega)
  linarith only [e,R.bonus]

def rowMins (x : ℕ) (ys : List ℕ) := (ys.map (min x)).sum

def runPairs (xs ys : List ℕ) := (xs.map fun x => rowMins x ys).sum

theorem row_min (x : ℕ) (ys : List ℕ) : min x ys.sum ≤ rowMins x ys := by
  unfold rowMins
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.sum_cons,List.map_cons]
    omega

theorem runs_min (xs ys : List ℕ) : min xs.sum ys.sum ≤ runPairs xs ys := by
  unfold runPairs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons,List.map_cons]
    have := row_min x ys
    omega

theorem cancel {K Z G delta P Q : ℤ} (left : 2*Z+2*P*Q+delta ≤ K)
    (right : G+2*Z-P*Q ≤ K) : 6*Z+2*G+delta ≤ 3*K := by
  linarith only [left,right]

/-- Use the very same isolated runs in both readings. -/
theorem symmetric {m u J q₁ q₂ G₁ G₂ delta : ℤ} (xs ys : List ℕ)
    (hx : m-u ≤ (xs.sum : ℤ)) (hy : m-u ≤ (ys.sum : ℤ))
    (qsum : q₁+q₂=u) (r₁ : Reading q₁ G₁) (r₂ : Reading q₂ G₂)
    (hδ : 0 ≤ delta)
    (left : 2*(runPairs xs ys : ℤ) + 2*xs.length*(ys.length : ℤ) + delta ≤ 2*u-J)
    (right₁ : G₁+2*(runPairs xs ys : ℤ) - (xs.length : ℤ)*ys.length ≤ 2*u-J)
    (right₂ : G₂+2*(runPairs xs ys : ℤ) - (xs.length : ℤ)*ys.length ≤ 2*u-J) :
    96*J ≤ -192*m+448*u-7*u^2 := by
  have hz : m-u ≤ (runPairs xs ys : ℤ) := by
    have := runs_min xs ys
    omega
  have c₁ := cancel left right₁
  have c₂ := cancel left right₂
  subst u
  linarith only [c₁,c₂,hz,hδ,marks r₁,marks r₂,sq_nonneg (q₁-q₂)]

end SquareFold.Large
