module

public import SquareFold.Directional

/-! Recover the linear loss of the half-credit estimate by retaining
the number of marks with a predecessor at distance two. -/
@[expose] public section
namespace SquareFold.Middle

theorem overlap_side {q G f g c d i j A B F : ℤ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (sx : 2*f+c+i+A=q) (sy : 2*g+d+j+B=q)
    (half : q^2-3*q ≤ 2*G) (sec : c^2+d^2+A*g+A*B ≤ F)
    (gain : (q-f)*(q-g)+f*g-c*j-d*i+F-3*q+f+2*g+2*i+j ≤ G) :
    q^2 ≤ 2*G+6*(f+c+i)+9 := by
  by_cases l : q ≤ 3
  · omega
  by_cases b : q ≤ 2*(f+c+i)
  · omega
  have a : 1 ≤ A := by omega
  have m : 0 ≤ A-c-i := by omega
  have y := mul_le_mul_of_nonneg_left (show j ≤ q-2*g by omega) hc
  have x := mul_le_mul_of_nonneg_left (show d ≤ q-2*g by omega) hi
  have z : c ≤ c^2 ∧ d ≤ d^2 := by
    constructor
    · by_cases t : c=0
      · simp [t]
      nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) hc]
    by_cases t : d=0
    · simp [t]
    nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) hd]
  have v := congrArg (fun t : ℤ => t*(q-2*g)) sx
  linarith only [v,x,y,z.1,z.2,sec,gain,sx,sy,hi,mul_nonneg hg (add_nonneg hc hi),
    mul_le_mul_of_nonneg_right a hb,mul_le_mul_of_nonneg_right (show 4 ≤ q by omega) m]

namespace Matrix
variable {q : ℤ} (p : Matrix q)

theorem squares :
    p.c^2+p.d^2+p.A*p.g+p.A*p.B+p.f*p.B ≤ p.second := by
  have y : p.d+p.B+p.g = q-p.g-p.j := by have := p.sizeY; omega
  unfold second
  rw [← y]
  linarith only [mul_le_mul_of_nonneg_right p.forceX p.hd,
    mul_le_mul_of_nonneg_right p.forceY p.hc]

theorem charged :
    p.product+p.second-3*q+2*p.f+2*p.g+p.i+p.j+p.z+p.singles-min p.f p.g ≤ p.credit := by
  have s := le_max_left p.main p.alternative
  have t := le_max_right (0:ℤ)
    (p.f*p.g+p.second-p.firstFirst-min p.stops (min (p.f-p.n) (p.g-p.m)))
  have z : min p.stops (min (p.f-p.n) (p.g-p.m)) ≤ min p.f p.g :=
    by have := p.hn; have := p.hm; omega
  unfold credit product
  unfold main firstFirst at *
  linarith only [s,t,z]

theorem overlapX : q^2 ≤ 2*p.credit+6*(p.f+p.c+p.i)+9 := by
  apply overlap_side p.hf p.hg p.hc p.hd p.hi p.hj p.ha p.hb p.sizeX p.sizeY p.half
    ((le_add_of_nonneg_right (mul_nonneg p.hf p.hb)).trans p.squares)
  have a : p.i ≤ p.z+p.singles := by unfold singles; omega
  have b := p.charged
  unfold product at b
  linarith only [a,b,min_le_left p.f p.g]

theorem overlapY : q^2 ≤ 2*p.credit+6*(p.g+p.d+p.j)+9 := by
  apply overlap_side (F := p.second) p.hg p.hf p.hd p.hc p.hj p.hi p.hb p.ha
    p.sizeY p.sizeX p.half
  · linarith only [p.squares,mul_nonneg p.ha p.hg]
  have a : p.j ≤ p.z+p.singles := by unfold singles; omega
  have b := p.charged
  unfold product at b
  linarith only [a,b,min_le_right p.f p.g]

end Matrix
end SquareFold.Middle
