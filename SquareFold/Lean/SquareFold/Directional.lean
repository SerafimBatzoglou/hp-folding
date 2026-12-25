module

public import SquareFold.HalfPrice
public import SquareFold.Flags

/-! Directed credits at the two complementary counts. The maximum
edge count can decrease by one when its split is necessarily uneven. -/
@[expose] public section
namespace SquareFold.Middle
namespace Matrix
variable {q : ℤ} (p : Matrix q)

def stops :=
  let s := min (min (p.f+p.c-p.n) (p.g+p.d-p.m))
    (min (q-p.f-p.i+p.c-p.firstFirst) (q-p.g-p.j+p.d-p.firstFirst))
  if p.h = p.f ∧ p.f = p.g ∧ 0 < p.g ∧ p.A+p.B+p.c+p.d=0 then min s (p.h-1)
  else s

def main :=
  (q-p.f)*(q-p.g)-p.c*p.j-p.d*p.i-(q-p.f)-(q-p.g)

def alternative :=
  let z' := max 0 (p.z-min p.f p.g+p.h)
  let r := p.i*(p.g+p.B)+p.j*(p.f+p.A)+p.i*p.j
  (q-p.f-p.i)*(q-p.g-p.j)-p.firstFirst-p.stops +
    max (p.singles+z') (r-(q-p.f)-(q-p.g))

/-- The paper's full lower bound G₀ for one reading. -/
def credit :=
  max p.main p.alternative +
  max 0 (p.f*p.g+p.second-p.firstFirst-min p.stops (min (p.f-p.n) (p.g-p.m))) +
  2*p.z+p.singles

theorem half : q^2-3*q ≤ 2*p.credit := by
  have lo := p.universal
  have a := le_max_left p.main p.alternative
  have adj : min p.stops (min (p.f-p.n) (p.g-p.m)) ≤ min p.f p.g :=
    by have := p.hn; have := p.hm; omega
  unfold credit
  unfold floor at lo
  unfold main at *
  omega

end Matrix

def upper (J : ℤ) := 27 + root (729-12*J)

def adjusted (J : ℤ) :=
  let U := upper J
  let Q := (U+1)/2
  if Q^2-3*Q ≤ 12*U-3*J then U else U-1

theorem odd_check {u J q : ℤ} (eq : u = upper J) (big : u ≤ 2*q)
    (h : q^2-3*q ≤ 12*u-3*J) :
    ((u+1)/2)^2-3*((u+1)/2) ≤ 12*u-3*J := by
  have l : 27 ≤ u := by unfold upper root at eq; omega
  have pos := mul_nonneg (show 0 ≤ q-(u+1)/2 by omega) (show 0 ≤ q+(u+1)/2-3 by omega)
  linarith only [pos,h]

theorem edge_bound {J u q r : ℤ} (sum : q+r=u)
    (left : q^2-3*q ≤ 12*u-3*J) (right : r^2-3*r ≤ 12*u-3*J) :
    0 ≤ 729-12*J ∧ u ≤ adjusted J := by
  have sq : (u-27)^2 ≤ 729-12*J := by
    subst u
    linarith only [left,right,sq_nonneg (q-r)]
  have hi : u ≤ upper J := by
    have := lower_root sq
    unfold upper
    omega
  refine ⟨(sq_nonneg _).trans sq,?_⟩
  simp only [adjusted]
  split
  · exact hi
  rename_i bad
  rcases hi.eq_or_lt with e|l
  · rw [← e] at bad
    rcases le_total q r with le|le
    · exact False.elim (bad (odd_check e (by omega) right))
    exact False.elim (bad (odd_check e (by omega) left))
  omega

end SquareFold.Middle
