module

public import HP3D.CompactTen

/-! A lower bound with just the two run counts and their two matched successor counts. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Ten
open Local.Batch.Quotient (observe)

def factor (μ R : ℝ) := 13/2*(2*(1-μ)-R)

def gain (μ R x n m u w : ℝ) :=
  μ*(n-u+(m-w)) + 9/4*(μ-R)*(2*x-n-m) + factor μ R*u*w

theorem product {a b i j d y n w e f : ℝ}
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (d0 : 0 ≤ d) (w0 : 0 ≤ w)
    (y0 : 0 ≤ y) (wd : w ≤ d) (wy : w ≤ y)
    (na : i ≤ n) (i0 : 0 ≤ i) (ea : e ≤ a) (fb : f ≤ b)
    (eq : j = 13/4*(e+f)*i*w) :
    j ≤ (a*d+b*y)*(n+9/4*i) := by
  have k : (e+f)*w ≤ a*d+b*y := by
    rw [add_mul]
    exact add_le_add (mul_le_mul ea wd w0 a0) (mul_le_mul fb wy w0 b0)
  have h : 13/4*i ≤ n+9/4*i := by linarith only [na]
  have t := mul_le_mul k h (by positivity)
    (add_nonneg (mul_nonneg a0 d0) (mul_nonneg b0 y0))
  linarith only [t,eq]

variable {p : ArcId → ℝ} (h : Flow p)
include h

theorem saved :
    gain (col p 2+col p 4) (col p 3) (col p 1) (col p 29) (col p 315)
      (col p 61) (col p 347) ≤
    Run.discount (col p)*(col p 2+col p 4) + Credits.price (col p) := by
  obtain ⟨l,r⟩ := h.clearance
  obtain ⟨a,b,_⟩ := Run.recovered h
  have u := sub_nonneg.mp a
  have w := sub_nonneg.mp b
  have L := product (h.unit 33).1 (h.unit 41).1 (h.unit 315).1 (h.unit 347).1
    (h.unit 325).1 w r.follow u (h.unit 61).1 l.clear l.blank rfl
  have R := product (h.unit 319).1 (h.unit 327).1 (h.unit 29).1 (h.unit 61).1
    (h.unit 39).1 u l.follow w (h.unit 347).1 r.clear r.blank rfl
  have T := mul_le_mul_of_nonneg_left r.pairs (h.unit 26).1
  have S := mul_le_mul_of_nonneg_right l.pairs (h.unit 312).1
  obtain ⟨d,e,_⟩ := Run.identities h
  have y := congrArg (fun v => (col p 2+col p 4-col p 3)*v) (congrArg₂ (· + ·) d e)
  unfold gain factor Run.discount Credits.price
  norm_num at L R T S
  linarith only [L,R,T,S,y]

theorem short (q : score (col p) < (observe (col p)).target) :
    (observe (col p)).base +
      gain (col p 2+col p 4) (col p 3) (col p 1) (col p 29) (col p 315)
        (col p 61) (col p 347) < 9*col p 1*(col p 2+col p 4) := by
  change 7/2 + col p 2 - (observe (col p)).target + _ < _
  linarith only [saved h,Credits.kept h,Run.lower h,q]

end Ten

end
end HP3D.Profile.Compact
