module

public import HP3D.CompactClearNear

/-! Use the match cap of 1/20 and a free tangent parameter for position 57. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Clear

def priceH (z : ℕ → ℝ) (i j : ℕ) (b : ℝ) :=
  let s := z (i+30)
  let m := z (j+29)
  z (j+42)*(Paired.Z z i*(3*s+5/4*(z (i+42)-z (i+61))) -
    b*s*(3/2*m+(b+1/20)*(z (i+29)+m/2)))

theorem bracket {z : ℕ → ℝ} {i j : ℕ} {b : ℝ} (p : ∀ l, 0 ≤ z l)
    (s : Slot.Data z i) (t : Slot.Data z j) (d : Paired.Data z i)
    (gb : z 2 ≤ b) (v : z 4 ≤ 1/20) :
    priceH z i j b ≤ z (i+43)*z (j+42)*Slot.H z i j := by
  have h : z (i+43) ≤ b := by linarith only [gb,d.single,p (i+29),p (i+31)]
  have e := mul_le_mul h (add_le_add gb v) (add_nonneg (p _) (p _)) ((p _).trans h)
  have a := mul_le_mul_of_nonneg_right h (mul_nonneg (p (i+30)) (p (j+29)))
  have c := mul_le_mul_of_nonneg_right e
    (show 0 ≤ z (i+30)*(z (i+29)+z (j+29)/2) by
      have := p (i+30)
      have := p (i+29)
      have := p (j+29)
      positivity)
  dsimp only [priceH,Slot.H]
  rw [d.safe,show z (i+42)-z (i+61) = z (i+60) by linarith only [d.paid],
    ← s.mass,← t.mass,mul_comm (z (i+43)) (z (j+42)),mul_assoc (z (j+42))]
  apply mul_le_mul_of_nonneg_left _ (p _)
  linarith only [a,c]


open Local.Batch.Quotient (observe)

def core (z : ℕ → ℝ) (i j : ℕ) (a b : ℝ) :=
  let μ := z 2+z 4
  let n := z (i+29)
  let m := z (j+29)
  9/4*((z 1-n)*(μ-z 3+Merge.loss z j+(1-μ)*z (j+64))+n*z (j+31))
    + 1/2*(μ-z (i+31))*((n+z (i+30))*m+z (i+42)*z (j+42))
    + Four.priceF z i j a + priceH z i j b
    + z (j+61)*((1-z 1)*(z 2-z 1-z 4)-μ*(n-z (i+61)))

theorem core_price {z : ℕ → ℝ} {i j : ℕ} {a b : ℝ} (p : ∀ l, 0 ≤ z l)
    (r : Range (observe z)) (d : Four.Data z i) (e : Paired.Data z i)
    (s : Slot.Data z i) (t : Slot.Data z j) (l : Merge.Counts z i j) (q : Merge.Counts z j i)
    (x : Slot.End z i j) (y : Slot.End z j i) (n : z 1 = z (i+29)+z (i+26))
    (av : a ≤ z 2+z 4) (bg : z 2 ≤ b) (v : z 4 ≤ 1/20) :
    core z i j a b ≤ Slot.block z i j := by
  dsimp only [core,Slot.block]
  apply add_le_add _ (Merge.singles_lower p r l q x.un)
  apply add_le_add _ (bracket p s t e bg v)
  apply add_le_add _ (Four.first p r s t l e x y av)
  rw [show z 1-z (i+29) = z (i+26) by linarith only [n],
    show z 2+z 4-z 3+Merge.loss z j = z (j+27) by unfold Merge.loss; ring,
    show z 2+z 4-z (i+31) = z (i+32) by linarith only [d.starts]]
  apply add_le_add_left
  have g := mul_le_mul_of_nonneg_right l.blank (p (j+64))
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl g) (p _)) le_rfl) (by norm_num)


open Paired (tail Z extras)
open Four (runLevels level_price)

def extra (z : ℕ → ℝ) (i j : ℕ) (τ : ℝ) :=
  let μ := z 2+z 4
  let y := tail z i
  5/4*z (i+30)*z (j+31) + 1/2*z (i+30)*(μ-z (i+31))*z (j+30)
    + 1/2*z (j+29)*(y*μ+z (i+52)*z (j+31))
    + y*(z (j+62)+(1-μ)*z (j+63)) + 1/4*y*tail z j*z (i+56)
    + 1/4*y*z (j+52)*Z z i + 1/8*y*y*(2*τ*z (j+57)-τ^2)
    + runLevels z i j

theorem extra_price (τ : ℝ) {z : ℕ → ℝ} {i j : ℕ} (p : ∀ l, 0 ≤ z l) (r : Four.Data z i) (d : Paired.Data z i) (e : Paired.Data z j)
    (a : Slot.Data z i) (b : Slot.Data z j) (l : Merge.Counts z i j) :
    extra z i j τ ≤ extras z i j := by
  have v : z 2+z 4-z (i+31) = z (i+32) := by linarith only [r.starts]
  have w := mul_le_mul_of_nonneg_left l.blank (mul_nonneg (p (i+51)) (p (j+63)))
  have f := mul_nonneg (mul_self_nonneg (z (i+51))) (sq_nonneg (z (j+57)-τ))
  dsimp only [extra,extras]
  rw [d.safe,d.tail,e.tail,d.late,d.early,← b.mass,v]
  linarith only [w,f,level_price p r d a l]

end Clear

end
end HP3D.Profile.Compact
