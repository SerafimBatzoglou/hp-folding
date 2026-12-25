module

public import SquareFold.Directional

/-! Bound the flag obstruction using the matrices already present
in the marked insertion proof. No separate flag scheduler is needed
for this symmetric inequality. -/
@[expose] public section
namespace SquareFold.Middle.Matrix

variable {q v : ℤ} (p : Matrix q)

theorem long_rectangle (lo : 0 ≤ v) (x : v ≤ q-p.f-p.c) (y : v ≤ q-p.g-p.d) :
    v^2 - 2*q ≤ p.credit := by
  have := p.sizeX
  have := p.sizeY
  have := p.hf
  have := p.hg
  have := p.ha
  have := p.hb
  have := p.hc
  have := p.hd
  have x' := mul_le_mul_of_nonneg_right (show p.c+p.i ≤ q-p.f by omega) p.hd
  have y' := mul_le_mul_of_nonneg_left (show p.j ≤ q-p.g by omega) p.hc
  have z := mul_le_mul x y lo (by omega)
  have m := le_max_left p.main p.alternative
  have e := le_max_left (0:ℤ)
    (p.f*p.g+p.second-p.firstFirst-min p.stops (min (p.f-p.n) (p.g-p.m)))
  have k : 0 ≤ p.singles := by unfold singles; omega
  unfold credit
  unfold main at *
  linarith only [p.hf,p.hg,x',y',z,m,e,k,p.hz]

theorem flag_credit (lo : 3 < v) (x : v ≤ q-p.f-p.c) (y : v ≤ q-p.g-p.d) :
    v*(v-3) ≤ p.credit := by
  by_cases small : 2*q ≤ 3*v
  · linarith only [p.long_rectangle (by omega) x y,small]
  have u := mul_nonneg (show 0 ≤ 2*q-3*v by omega) (show 0 ≤ 2*q+3*v-6 by omega)
  linarith only [p.half,u,sq_nonneg v,lo]

end SquareFold.Middle.Matrix
