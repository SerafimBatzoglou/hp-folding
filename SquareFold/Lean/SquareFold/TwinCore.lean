module

public import SquareFold.ExactMarkScan

/-! Each short or second-only population can be paid from the
unused terms of the curved estimate. The two sides share a credit. -/
@[expose] public section
namespace SquareFold.Middle

theorem twin_mono {q l r f a b A B : ℤ} (big : 7 ≤ q)
    (lx : l ≤ q) (ry : r ≤ q) (left : a ≤ A) (right : b ≤ B) :
    twinCore q l r f a b ≤ twinCore q l r f A B := by
  have dx : 8 ≤ firstCoeff q l r := by unfold firstCoeff; split <;> omega
  have dy : 8 ≤ secondCoeff q l r := by unfold secondCoeff; split <;> omega
  have diff : max 0 (max (q-2*f-a) (2*l-q-b)) ≤
      max 0 (max (q-2*f-A) (2*l-q-B)) + (A-a)+(B-b) := by omega
  unfold twinCore
  linarith only [diff,mul_nonneg (sub_nonneg.mpr dx) (sub_nonneg.mpr left),
    mul_nonneg (sub_nonneg.mpr dy) (sub_nonneg.mpr right)]

theorem exact_mark_mono {q l r f a b A B : ℤ} (big : 10 ≤ q)
    (lx : l ≤ q) (ry : r ≤ q)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (left : a ≤ A) (right : b ≤ B)
    (la : A ≤ l) (rb : B ≤ r) :
    twinCore q l r f a b + markCorrection l r a b ≤
      twinCore q l r f A B + markCorrection l r A B := by
  have dx : 0 ≤ firstCoeff q l r+l-8-A-a+2*b := by unfold firstCoeff; split <;> omega
  have dy : 0 ≤ secondCoeff q l r+r-8-B-b+2*A := by unfold secondCoeff; split <;> omega
  have diff : max 0 (max (q-2*f-a) (2*l-q-b)) ≤
      max 0 (max (q-2*f-A) (2*l-q-B)) + (A-a)+(B-b) := by omega
  unfold twinCore markCorrection
  linarith only [diff,mul_nonneg dx (sub_nonneg.mpr left),mul_nonneg dy (sub_nonneg.mpr right)]

namespace Matrix
variable {q : ℤ} (p : Matrix q)

theorem exact_curved :
    let l := p.A+p.n
    let r := p.B+p.m
    4*q^2 + (4*q-l)*p.A + (4*q-r)*p.B + 8*(r*p.c+l*p.d) + (p.i-p.c+p.j-p.d)^2 +
      markCorrection l r p.A p.B ≤
      8*(p.product+p.second) := by
  intro l r
  obtain ⟨lo,hi⟩ := p.imbalance
  have err := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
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
  unfold markCorrection
  linarith only [prod,err,z]

theorem exact_twin_core (left : 2 ≤ p.A+p.n) (right : 2 ≤ p.B+p.m)
    (opp : p.g ≤ q-(p.A+p.n)) :
    twinCore q (p.A+p.n) (p.B+p.m) p.f p.A p.B +
      markCorrection (p.A+p.n) (p.B+p.m) p.A p.B ≤ 8*p.credit := by
  let l := p.A+p.n
  let r := p.B+p.m
  have charge : max 0 (max (q-2*p.f-p.A) (2*l-q-p.B)) ≤
      (r-1)*p.c+(l-1)*p.d+p.z+p.singles := by
    have i : p.i ≤ p.z+p.singles := by unfold singles; omega
    have j : p.j ≤ p.z+p.singles := by unfold singles; omega
    have c : p.c ≤ (r-1)*p.c := le_mul_of_one_le_left p.hc (by unfold r; omega)
    have d : p.d ≤ (l-1)*p.d := le_mul_of_one_le_left p.hd (by unfold l; omega)
    have := p.sizeX
    have := p.sizeY
    have := p.hc
    have := p.hd
    have := p.hi
    unfold l r at *
    omega
  have z := p.exact_curved
  have sq := sq_nonneg (p.i-p.c+p.j-p.d)
  change twinCore q l r p.f p.A p.B + markCorrection l r p.A p.B ≤ _
  unfold twinCore firstCoeff secondCoeff
  by_cases e : l ≤ r
  · rw [ite_eq_left e,ite_eq_left e,max_eq_right e]
    unfold l r at *
    linarith only [z,sq,charge,p.charge_full,min_le_right (p.f-p.n) (p.g-p.m),
      p.sizeX,p.sizeY,p.hd,p.hj]
  rw [ite_eq_right e,ite_eq_right e,max_eq_left (by omega)]
  unfold l r at *
  linarith only [z,sq,charge,p.charge_full,min_le_left (p.f-p.n) (p.g-p.m),
    p.sizeX,p.sizeY,p.hc,p.hi]

theorem twin_core (left : 2 ≤ p.A+p.n) (right : 2 ≤ p.B+p.m)
    (opp : p.g ≤ q-(p.A+p.n)) :
    twinCore q (p.A+p.n) (p.B+p.m) p.f p.A p.B ≤ 8*p.credit := by
  have z : 0 ≤ markCorrection (p.A+p.n) (p.B+p.m) p.A p.B := by
    unfold markCorrection
    linarith only [mul_nonneg p.ha p.hb,mul_nonneg p.ha p.hn,mul_nonneg p.hb p.hm]
  exact le_trans (le_add_of_nonneg_right z) (p.exact_twin_core left right opp)

end Matrix
end SquareFold.Middle
