module

public import SquareFold.Credit

/-! Sharpen the marked-product estimate using just the mixed-edge
constraints of the directed edge matrix. Letters are as in the
manuscript, with i,j the second-only counts. -/
@[expose] public section
namespace SquareFold.Middle

private theorem half_missing {c d i j v w : ℤ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (vx : c+i ≤ v) (vy : d+j ≤ w)
    (left : 2*c ≤ v) (right : 2*d ≤ w) :
    2*(c*j+d*i) ≤ v*w := by
  linarith only [mul_le_mul_of_nonneg_left vx hd, mul_le_mul_of_nonneg_left vy hc,
    mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr right)]

theorem mixed_missing {c d i j v w : ℤ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (vx : c+i ≤ v) (vy : d+j ≤ w)
    (mix₁ : 2*(c+j) ≤ v+w) (mix₂ : 2*(d+i) ≤ v+w) :
    2*(c*j+d*i) ≤ v*w := by
  by_cases both : 2*c ≤ v ∧ 2*d ≤ w
  · exact half_missing hc hd vx vy both.1 both.2
  have h := half_missing (v := v) (w := w) hi hj (i := c) (j := d)
    (by omega) (by omega) (by omega) (by omega)
  linarith only [h]

/-- Counts from one direction. A and B are long first-only units.
The overlap at each paired mixed edge uses one mixed edge of each
orientation. The unpaired mixed edges must meet long singletons. -/
structure Matrix (q : ℤ) where
  f : ℤ
  g : ℤ
  c : ℤ
  d : ℤ
  i : ℤ
  j : ℤ
  A : ℤ
  B : ℤ
  z : ℤ
  h : ℤ
  n : ℤ
  m : ℤ
  hf : 0 ≤ f
  hg : 0 ≤ g
  hc : 0 ≤ c
  hd : 0 ≤ d
  hi : 0 ≤ i
  hj : 0 ≤ j
  ha : 0 ≤ A
  hb : 0 ≤ B
  hz : 0 ≤ z
  hn : 0 ≤ n
  hm : 0 ≤ m
  sizeX : 2*f+c+i+A = q
  sizeY : 2*g+d+j+B = q
  pairedX : z+h ≤ f+i
  pairedY : z+h ≤ g+j
  singleX : g+j-z-h ≤ A
  singleY : f+i-z-h ≤ B
  forceX : d ≤ A+n
  forceY : c ≤ B+m

namespace Matrix
variable {q : ℤ} (p : Matrix q)

def product := (q-p.f)*(q-p.g)+p.f*p.g-p.c*p.j-p.d*p.i

theorem product_bound : q^2 ≤ 2*p.product := by
  have := p.ha
  have := p.hb
  have := p.sizeX
  have := p.sizeY
  have := p.pairedX
  have := p.pairedY
  have := p.singleX
  have := p.singleY
  have adj := mixed_missing (v := q-2*p.f) (w := q-2*p.g)
    p.hc p.hd p.hi p.hj (by omega) (by omega) (by omega) (by omega)
  unfold product
  linarith only [adj]

end Matrix
end SquareFold.Middle
