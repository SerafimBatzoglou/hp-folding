module

public import SquareFold.PairedCredit

/-! The unused part of the matrix estimate and the second free
product can be applied together, without a scan of double counts. -/
@[expose] public section
namespace SquareFold.Middle

def firstPayment (d q y l : ℤ) :=
  max (d * max 0 (2*l-q)) (min d (8*(y-q-1)) * (l-1)-8)

def firstCoeff (q l r : ℤ) := if l ≤ r then 4*q-8-l else 4*q-12-l

def spareCost (q x y k l r : ℤ) :=
  let d := firstCoeff q l r
  let w := firstPayment d q y l
  4*(q^2-q)-8*(q-max l r)+(4*q-12-r)*max 0 (2*r-q) +
    (if k+3 ≤ r then max w (firstPayment (d-8) q y l + 8*(2*x-q-4)) else w)

namespace Matrix
variable {q : ℤ} (p : Matrix q)

theorem refined {l r : ℤ} (left : p.A ≤ l) (right : p.B ≤ r) :
    4*q^2 + (4*q-l)*p.A + (4*q-r)*p.B + 8*(p.c^2+p.d^2) ≤
      8*(p.product+p.second) := by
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
  linarith only [prod,err,ab,p.squares,sq_nonneg (p.i-p.c+(p.j-p.d))]

private theorem le_sq {x : ℤ} (h : 0 ≤ x) : x ≤ x^2 := by
  rcases h.eq_or_lt with rfl|lt
  · decide
  linarith only [mul_nonneg h (show 0 ≤ x-1 by omega)]

theorem residual :
    let l := p.A+p.n
    let r := p.B+p.m
    4*(q^2-q)-8*(q-max l r)+firstCoeff q l r*p.A+(4*q-12-r)*p.B+
      8*max 0 (q-2*p.f-p.A-1) ≤ 8*p.credit := by
  intro l r
  have slack : max 0 (q-2*p.f-p.A-1) ≤ p.c^2-p.c+p.z+p.singles := by
    have i : p.i ≤ p.z+p.singles := by unfold singles; omega
    apply max_le <;> linarith only [i,p.hi,p.sizeX,le_sq p.hc,sq_nonneg (p.c-1)]
  have z := p.refined (show p.A ≤ l from le_add_of_nonneg_right p.hn)
    (show p.B ≤ r from le_add_of_nonneg_right p.hm)
  unfold firstCoeff
  split
  · rename_i e
    rw [max_eq_right e]
    unfold l r at *
    linarith only [z,p.charge_full,min_le_right (p.f-p.n) (p.g-p.m),
      p.sizeX,p.sizeY,p.hd,p.hj,slack,le_sq p.hd]
  rename_i e
  rw [max_eq_left (by omega)]
  unfold l r at *
  linarith only [z,p.charge_full,min_le_left (p.f-p.n) (p.g-p.m),
    p.sizeX,p.sizeY,p.hc,p.hi,p.hb,slack,le_sq p.hd]

end Matrix
end SquareFold.Middle
