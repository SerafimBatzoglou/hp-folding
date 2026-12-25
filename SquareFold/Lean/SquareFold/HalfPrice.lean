module

public import SquareFold.MixedEdges

/-! Bound the opening losses after protecting second credits. -/
@[expose] public section
namespace SquareFold.Middle

/-- One half of the compensation. The opposite half uses the same
statement with the two orientations interchanged. -/
theorem protect {A B g d n j : ℤ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hn : 0 ≤ n) (hj : 0 ≤ j) (forced : d ≤ A+n)
    (size : 2 ≤ 2*g+d+j+B) (le : A ≤ 2*g+d+j+B) :
    3*(d+A) ≤ 4*(A*(g+d)+n*d)+2*A*B+3*j := by
  have sq := mul_le_mul_of_nonneg_right forced hd
  have lin : d ≤ d^2 := by
    rcases hd.eq_or_lt with rfl|lt
    · decide
    nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ d by omega) hd]
  have ag := mul_nonneg ha hg
  have ab := mul_nonneg ha hb
  have nd := mul_nonneg hn hd
  by_cases one : 1 ≤ g
  · linarith only [lin,sq,ha,hd,hj,ab,mul_le_mul_of_nonneg_left one ha]
  by_cases two : 2 ≤ B
  · linarith only [lin,sq,ha,hd,hj,ag,mul_le_mul_of_nonneg_left two ha]
  by_cases many : 2 ≤ d
  · linarith only [sq,hj,ab,ag,nd,mul_le_mul_of_nonneg_left many ha,
      mul_le_mul_of_nonneg_right many hd,ha,hd]
  have gg : g=0 := by omega
  subst g
  rcases (show d=0 ∨ d=1 by omega) with e|e <;>
    rcases (show B=0 ∨ B=1 by omega) with f|f <;>
    simp only [e,f,zero_add,mul_zero,mul_one] at * <;> omega

namespace Matrix
variable {q G : ℤ} (p : Matrix q)

def second := p.A*(q-p.g-p.j) + (p.f+p.c)*p.B + p.n*p.d + p.c*p.m

theorem correction (size : 2 ≤ q) :
    3*(p.c+p.d+p.A+p.B) ≤ 4*p.second+3*(p.i+p.j) := by
  have sx := p.sizeX
  have sy := p.sizeY
  have := p.hf
  have := p.hg
  have := p.hc
  have := p.hd
  have := p.hi
  have := p.hj
  have left := protect p.ha p.hb p.hg p.hd p.hn p.hj p.forceX (by omega) (by omega)
  have right := protect p.hb p.ha p.hf p.hc p.hm p.hi p.forceY (by omega) (by omega)
  unfold second
  linarith only [left,right,congrArg (fun t : ℤ => p.A*t) sy]

def singles := max 0 (p.i-p.z) + max 0 (p.j-p.z)

def firstFirst := q-p.f-p.i-p.g-p.j+p.z

/-- The first argument of the maximum in the paper's credit bound
suffices. Replace the subtracted minimum by min(f,g). -/
def floor :=
  (q-p.f)*(q-p.g)-p.c*p.j-p.d*p.i-(q-p.f)-(q-p.g) +
  max 0 (p.f*p.g+p.second-p.firstFirst-min p.f p.g) + 2*p.z+p.singles

theorem floor_bound (size : 2 ≤ q) : q^2-3*q ≤ 2*p.floor := by
  have charge := le_max_right (0:ℤ) (p.f*p.g+p.second-p.firstFirst-min p.f p.g)
  have overlaps : p.i+p.j ≤ 2*(p.z+p.singles) := by
    unfold singles
    omega
  have short : 2*min p.f p.g ≤ p.f+p.g := by omega
  have prod := p.product_bound
  unfold product at prod
  unfold floor firstFirst at *
  linarith only [prod,charge,short,overlaps,p.correction size,p.sizeX,p.sizeY]

theorem universal : q^2-3*q ≤ 2*p.floor := by
  by_cases h : 2 ≤ q
  · exact p.floor_bound h
  have := p.sizeX
  have := p.sizeY
  have := p.ha
  have := p.hb
  have := p.hi
  have := p.hj
  have := p.hc
  have := p.hd
  have := p.hf
  have := p.hg
  have f : p.f = 0 := by omega
  have g : p.g = 0 := by omega
  have prod := p.product_bound
  have singles : 0 ≤ p.singles := by unfold Matrix.singles; omega
  simp only [product,f,g,zero_mul,add_zero,sub_zero] at prod
  simp only [floor,f,g,zero_mul,zero_add,sub_zero]
  rcases (show q=0 ∨ q=1 by omega) with rfl|rfl <;>
    norm_num at prod ⊢ <;> have := p.hz <;> omega

end Matrix
end SquareFold.Middle
