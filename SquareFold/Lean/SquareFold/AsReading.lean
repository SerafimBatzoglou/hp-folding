module

public import SquareFold.EdgeMatrix

/-! The edge counts also supply the premises of the earlier, weaker
marked-product lemma used by the common large-range ledger. -/
@[expose] public section
namespace SquareFold.Middle.Matrix
open Large

variable {q G : ℤ} (p : Matrix q)

theorem nonneg_second : 0 ≤ p.second := by
  have a := p.sizeY
  have r := p.hg
  have hd := p.hd
  have hb := p.hb
  unfold second
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg p.ha (by omega)) (mul_nonneg (add_nonneg p.hf p.hc) p.hb))
    (mul_nonneg p.hn p.hd)) (mul_nonneg p.hc p.hm)

theorem old (mg : p.m ≤ p.g) : p.product-2*q ≤ p.floor := by
  have single : 0 ≤ p.singles := by unfold singles; omega
  have keep := le_max_left (0:ℤ) (p.f*p.g+p.second-p.firstFirst-min p.f p.g)
  unfold floor product
  by_cases e : p.f=0 ∨ p.g=0
  · have eq : p.f*p.g=0 := mul_eq_zero.mpr e
    linarith only [p.hf,p.hg,p.hz,keep,eq,single]
  have first : p.firstFirst + min p.f p.g ≤ p.f+p.g+p.A+p.B+p.z := by
    unfold firstFirst
    have := p.sizeX
    have := p.forceY
    have := p.hj
    omega
  have second : p.A+p.B ≤ p.second := by
    have := p.sizeY
    have := p.hg
    have := p.hf
    have := p.hb
    have := p.hd
    have := p.hc
    unfold Matrix.second
    linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ q-p.g-p.j by omega) p.ha,
      mul_le_mul_of_nonneg_right (show 1 ≤ p.f+p.c by omega) p.hb,
      mul_nonneg p.hn p.hd,mul_nonneg p.hc p.hm]
  have bonus := le_max_right (0:ℤ) (p.f*p.g+p.second-p.firstFirst-min p.f p.g)
  linarith only [p.hz,first,second,bonus,single]

theorem floor_le : p.floor ≤ p.credit := by
  have a := le_max_left p.main p.alternative
  have adj : min p.stops (min (p.f-p.n) (p.g-p.m)) ≤ min p.f p.g :=
    by have := p.hn; have := p.hm; omega
  unfold credit floor
  unfold main at *
  omega

def reading (nf : p.n ≤ p.f) (mg : p.m ≤ p.g)
    (bound : p.credit ≤ G) : Reading q G where
  r := q-p.f
  s := q-p.g
  c := p.c
  d := p.d
  e := p.i
  h := p.j
  hc := p.hc
  hd := p.hd
  he := p.hi
  hh := p.hj
  vx := by have := p.sizeX; have := p.ha; omega
  vy := by have := p.sizeY; have := p.hb; omega
  forceY := by have := p.sizeY; have := p.forceY; omega
  forceX := by have := p.sizeX; have := p.forceX; omega
  bonus := by
    have old := (p.old mg).trans (p.floor_le.trans bound)
    unfold product at old
    linarith only [old]

end SquareFold.Middle.Matrix
namespace SquareFold.Units
open Large

def reading (s t : Finset ℤ) {G : ℤ} (bound : (matrix s t).credit ≤ G) :
    Reading (marks s t).card G :=
  (matrix s t).reading
    (Int.ofNat_le.mpr (Finset.card_filter_le (both s t) _))
    (Int.ofNat_le.mpr (Finset.card_filter_le (both t s) _)) bound

end SquareFold.Units
