module

public import SquareFold.Directional

/-! Additional credit in a reading with many marks separated
by at least two lattice steps beyond a unit gap. The only added
hypotheses are cardinality bounds on actual subclasses. -/
@[expose] public section
namespace SquareFold.Middle.Matrix

variable {q : ℤ} (p : Matrix q)

/-- Keep the squares of the two short first-only counts. -/
theorem short_squares : p.c^2+p.d^2 ≤ p.second := by
  have y : p.d+p.B+p.g = q-p.g-p.j := by have := p.sizeY; omega
  unfold second
  rw [← y]
  linarith only [mul_le_mul_of_nonneg_right p.forceX p.hd,
    mul_le_mul_of_nonneg_right p.forceY p.hc,mul_nonneg p.ha p.hb,
    mul_nonneg p.ha p.hg,mul_nonneg p.hf p.hb]

/-- Write s for the larger number of units with marks on either
side. A mixed failure uses one short first-only mark. -/
theorem mixed_cap {s : ℤ} (nf : p.n ≤ p.f) (mg : p.m ≤ p.g)
    (l : q-p.f ≤ s) (r : q-p.g ≤ s) :
    6*(p.c*p.j+p.d*p.i-p.second) ≤ s^2 := by
  have := p.forceX
  have := p.forceY
  have := p.sizeX
  have := p.sizeY
  have x := mul_le_mul_of_nonneg_left (show p.j ≤ s-p.c-p.d by omega) p.hc
  have y := mul_le_mul_of_nonneg_left (show p.i ≤ s-p.c-p.d by omega) p.hd
  linarith only [x,y,p.short_squares,sq_nonneg (s-3*(p.c+p.d)),sq_nonneg (p.c-p.d)]

theorem rectangle {P : ℤ} (nf : p.n ≤ p.f) (mg : p.m ≤ p.g)
    (x : P ≤ q-p.f) (y : P ≤ q-p.g) :
    let s := max (q-p.f) (q-p.g)
    6*P*s-s^2-18*s ≤ 6*p.credit := by
  intro s
  have a : q-p.f ≤ s := le_max_left _ _
  have b : q-p.g ≤ s := le_max_right _ _
  have z : s ≤ q := by unfold s; have := p.hf; have := p.hg; omega
  have pr : P*s ≤ (q-p.f)*(q-p.g) := by
    have : 0 ≤ s := by have := p.sizeX; have := p.hc; have := p.ha; have := p.hi; have := p.hf; omega
    rcases max_choice (q-p.f) (q-p.g) with e|e
    · exact (mul_le_mul_of_nonneg_right y this).trans_eq (by rw [show s=q-p.f from e,mul_comm])
    exact (mul_le_mul_of_nonneg_right x this).trans_eq (by rw [show s=q-p.g from e])
  have h := p.mixed_cap nf mg a b
  have h₁ := le_max_left p.main p.alternative
  have h₂ := le_max_right (0:ℤ)
    (p.f*p.g+p.second-p.firstFirst-min p.stops (min (p.f-p.n) (p.g-p.m)))
  have j : p.firstFirst + min p.stops (min (p.f-p.n) (p.g-p.m)) ≤ s+p.z := by
    unfold firstFirst
    have := p.hi
    have := p.hj
    have := p.hn
    omega
  have k : 0 ≤ p.singles := by unfold singles; omega
  unfold credit
  unfold main at *
  linarith only [pr,h,h₁,h₂,j,k,p.hz,mul_nonneg p.hf p.hg,a,b]

theorem spaced {P : ℤ} (nf : p.n ≤ p.f) (mg : p.m ≤ p.g)
    (x : P ≤ q-p.f) (y : P ≤ q-p.g) (lo : 6 ≤ P) :
    5*P^2-18*P ≤ 6*p.credit := by
  let s := max (q-p.f) (q-p.g)
  have a : P ≤ s := le_max_of_le_left x
  have z : s ≤ q := by unfold s; have := p.hf; have := p.hg; omega
  by_cases small : s ≤ 2*P
  · have u := mul_nonneg (show 0 ≤ s-P by omega) (show 0 ≤ 5*P-s-18 by omega)
    have v : 6*P*s-s^2-18*s ≤ 6*p.credit := p.rectangle nf mg x y
    linarith only [u,v]
  have u := mul_nonneg (show 0 ≤ q-2*P by omega) (show 0 ≤ q+2*P-3 by omega)
  linarith only [p.half,u,sq_nonneg P]

end SquareFold.Middle.Matrix
