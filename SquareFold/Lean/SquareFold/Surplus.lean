module

public import SquareFold.OverlapCredit

/-! A long entry helps the mixed product even when the opposite
population of isolated sites is small. Use the exact number of
lost openings on fully marked doubles as well. -/
@[expose] public section
namespace SquareFold.Middle.Matrix

variable {q : ℤ} (p : Matrix q)

theorem imbalance :
    -(p.A+p.B) ≤ (p.i-p.c)-(p.j-p.d) ∧
    (p.i-p.c)-(p.j-p.d) ≤ p.A+p.B := by
  have := p.sizeX
  have := p.sizeY
  have := p.pairedX
  have := p.pairedY
  have := p.singleX
  have := p.singleY
  omega

theorem surplus :
    4*q^2 + 3*q*(p.A+p.B) + 8*(p.c^2+p.d^2) ≤ 8*(p.product+p.second) := by
  obtain ⟨lo,hi⟩ := p.imbalance
  have err := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  have ab : (p.A-p.B)^2 ≤ q*(p.A+p.B) := by
    have := p.sizeX
    have := p.sizeY
    have := p.hc
    have := p.hd
    have := p.hi
    have := p.hj
    have := p.hf
    have := p.hg
    linarith only [mul_le_mul_of_nonneg_right (show p.A ≤ q by omega) p.ha,
      mul_le_mul_of_nonneg_right (show p.B ≤ q by omega) p.hb,mul_nonneg p.ha p.hb]
  have prod : 2*p.product-q^2+2*(p.A*p.g+p.A*p.B+p.f*p.B) =
      q*(p.A+p.B)+p.A*p.B+(p.i-p.c)*(p.j-p.d) := by
    have x := congrArg (fun z : ℤ => (z-2*p.f-p.A)*(q-2*p.g-p.B)) p.sizeX
    have y := congrArg (fun z : ℤ => (p.c+p.i)*(z-2*p.g-p.B)) p.sizeY
    unfold product
    linarith only [x,y]
  linarith only [prod,err,ab,p.squares,sq_nonneg (p.i-p.c+(p.j-p.d))]

theorem charge_full :
    p.product+p.second-3*q+2*p.f+2*p.g+p.i+p.j+p.z+p.singles-
      min (p.f-p.n) (p.g-p.m) ≤ p.credit := by
  have s := le_max_left p.main p.alternative
  have t := le_max_right (0:ℤ)
    (p.f*p.g+p.second-p.firstFirst-min p.stops (min (p.f-p.n) (p.g-p.m)))
  have z := min_le_right p.stops (min (p.f-p.n) (p.g-p.m))
  unfold credit product
  unfold main firstFirst at *
  linarith only [s,t,z]

private theorem integer_square {x : ℤ} (h : 0 ≤ x) : x ≤ x^2 := by
  rcases h.eq_or_lt with rfl|lt
  · decide
  linarith only [mul_nonneg h (show 0 ≤ x-1 by omega)]

theorem exact_overlap (nf : p.n ≤ p.f) (mg : p.m ≤ p.g) :
    let extra := (3*q-20)*(p.A+p.B)
    4*(q^2+q)+extra ≤ 8*p.credit+24*(q-p.A-p.n) ∧
    4*(q^2+q)+extra ≤ 8*p.credit+24*(q-p.B-p.m) := by
  have z : 0 ≤ p.singles := by unfold singles; omega
  dsimp only
  constructor
  · linarith only [p.surplus,p.charge_full,min_le_left (p.f-p.n) (p.g-p.m),
      nf,p.sizeX,p.sizeY,p.hc,p.hi,p.hb,p.hz,z,integer_square p.hd,sq_nonneg p.c]
  linarith only [p.surplus,p.charge_full,min_le_right (p.f-p.n) (p.g-p.m),
    mg,p.sizeX,p.sizeY,p.hd,p.hj,p.ha,p.hz,z,integer_square p.hc,sq_nonneg p.d]

end SquareFold.Middle.Matrix
