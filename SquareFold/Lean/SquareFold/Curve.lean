module

public import SquareFold.SplitPrice

/-! Retain a square of the imbalance between the short and second-only
populations. A tangent to this square needs only the count f. -/
@[expose] public section
namespace SquareFold.Middle

def secondCoeff (q l r : ℤ) := if l ≤ r then 4*q-12-r else 4*q-8-r

def curvature (q l r f : ℤ) :=
  let a := max 0 (q-2*f-l)
  let t := min (max 0 (a-l)) (2*r-4)
  8*a+t*(2*(a-l)-t)

namespace Matrix
variable {q : ℤ} (p : Matrix q)

theorem curved :
    let l := p.A+p.n
    let r := p.B+p.m
    4*q^2 + (4*q-l)*p.A + (4*q-r)*p.B + 8*(r*p.c+l*p.d) + (p.i-p.c+p.j-p.d)^2 ≤
      8*(p.product+p.second) := by
  intro l r
  have left : p.A ≤ l := le_add_of_nonneg_right p.hn
  have right : p.B ≤ r := le_add_of_nonneg_right p.hm
  obtain ⟨lo,hi⟩ := p.imbalance
  have err := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  have ab : (p.A-p.B)^2 ≤ l*p.A + r*p.B := by
    linarith only [mul_le_mul_of_nonneg_right left p.ha,
      mul_le_mul_of_nonneg_right right p.hb,mul_nonneg p.ha p.hb]
  have prod : 2*p.product-q^2+2*(p.A*p.g+p.A*p.B+p.f*p.B) =
      q*(p.A+p.B)+p.A*p.B+(p.i-p.c)*(p.j-p.d) := by
    have x := congrArg (fun z : ℤ => (z-2*p.f-p.A)*(q-2*p.g-p.B)) p.sizeX
    have y := congrArg (fun z : ℤ => (p.c+p.i)*(z-2*p.g-p.B)) p.sizeY
    unfold product
    linarith only [x,y]
  have z : r*p.c+l*p.d+p.A*p.g+p.A*p.B+p.f*p.B = p.second := by
    have y : p.d+p.B+p.g = q-p.g-p.j := by have := p.sizeY; omega
    unfold second l r
    rw [← y]
    ring
  linarith only [prod,err,ab,z]

theorem tangent (many : 2 ≤ p.B+p.m) :
    let l := p.A+p.n
    let r := p.B+p.m
    curvature q l r p.f ≤ (p.i-p.c+p.j-p.d)^2 +
      8*((r-1)*p.c+(l-1)*p.d+p.z+p.singles) := by
  intro l r
  have pos : 0 ≤ (l-1)*p.d := by
    have d : p.d ≤ l := p.forceX
    rcases p.hd.eq_or_lt with h|h
    · rw [← h,mul_zero]
    exact mul_nonneg (by omega) p.hd
  let a := max 0 (q-2*p.f-l)
  let t := min (max 0 (a-l)) (2*r-4)
  let P := p.i-p.c+p.j-p.d
  have aa : a ≤ p.c+p.i := by
    have := p.sizeX
    have := p.hn
    have := p.hc
    have := p.hi
    unfold a l
    omega
  have b : a-l-2*p.c ≤ P := by
    have : p.d ≤ l := p.forceX
    have := p.hj
    unfold P
    omega
  have tp : 0 ≤ t := by unfold t r; omega
  have tm : t ≤ 2*r-4 := min_le_right _ _
  have i : p.i ≤ p.z+p.singles := by unfold singles; omega
  change 8*a+t*(2*(a-l)-t) ≤ P^2+_
  linarith only [aa,i,pos,sq_nonneg (P-t),mul_le_mul_of_nonneg_left b tp,
    mul_le_mul_of_nonneg_right tm p.hc]

theorem curved_price (many : 2 ≤ p.B+p.m) :
    let l := p.A+p.n
    let r := p.B+p.m
    4*(q^2-q)-8*(q-max l r)+firstCoeff q l r*p.A+secondCoeff q l r*p.B+
      curvature q l r p.f ≤ 8*p.credit := by
  intro l r
  have h := p.tangent many
  have z := p.curved
  unfold firstCoeff secondCoeff
  by_cases e : l ≤ r
  · rw [ite_eq_left e,ite_eq_left e,max_eq_right e]
    unfold l r at *
    linarith only [z,h,p.charge_full,min_le_right (p.f-p.n) (p.g-p.m),
      p.sizeX,p.sizeY,p.hd,p.hj]
  rw [ite_eq_right e,ite_eq_right e,max_eq_left (by omega)]
  unfold l r at *
  linarith only [z,h,p.charge_full,min_le_left (p.f-p.n) (p.g-p.m),
    p.sizeX,p.sizeY,p.hc,p.hi]

end Matrix
end SquareFold.Middle
