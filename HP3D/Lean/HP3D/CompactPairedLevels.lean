module

public import HP3D.CompactPairedTangent

/-! Charge longer unmatched runs, bounding column 86 before changing any other mask. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Paired

variable {z : ℕ → ℝ} {i j : ℕ}

def runLevels (z : ℕ → ℝ) (i j : ℕ) :=
  let m := z 2+z 4
  let a := z 4+z (i+29)
  let r := z (i+52)
  let d := z (i+71)
  let y := z (i+73)
  5/4*((r-d)*(z (j+65)+m*z (j+75)+a*z (j+76))
    + d*(z (j+77)+z (j+80)+m*z (j+78)+a*(z (j+79)+z (j+82)))
    + y*(z (j+83)+a*z (j+85))
    + z (i+36)*(1-m-z 3+Merge.loss z i)*z (j+52))

theorem level_price (p : ∀ l, 0 ≤ z l) (d : Data z i)
    (a : Slot.Data z i) (l : Merge.Counts z i j) :
    runLevels z i j ≤ levels z i j := by
  have q (x y : ℕ) := mul_le_mul_of_nonneg_left d.tall (mul_nonneg (p (i+x)) (p (j+y)))
  have c := mul_le_mul_of_nonneg_left l.separated (mul_nonneg (p (i+36)) (p (j+52)))
  dsimp only [runLevels,levels]
  rw [← a.mass,d.same,d.triple,show z (i+52)-z (i+71) = z (i+34) by linarith only [d.double]]
  linarith only [c,q 34 76,q 71 79,q 71 82,q 73 85]

def Z (z : ℕ → ℝ) (i : ℕ) := z 2-z (i+29)-z (i+31)
def tail (z : ℕ → ℝ) (i : ℕ) := z 1-z (i+29)-z (i+52)

theorem Data.safe (d : Data z i) : Z z i = z (i+43) := by
  unfold Z
  linarith only [d.single]

theorem Data.tail (d : Data z i) : tail z i = z (i+51) := by
  unfold Paired.tail
  linarith only [d.omitted]

def extra (z : ℕ → ℝ) (i j : ℕ) :=
  let μ := z 2+z 4
  let y := tail z i
  5/4*z (i+30)*z (j+31) + 1/2*z (i+30)*(μ-z 3)*z (j+30)
    + 1/2*z (j+29)*(y*μ+z (i+52)*z (j+31))
    + y*(z (j+62)+(1-μ)*z (j+63)) + 1/4*y*tail z j*z (i+56)
    + 1/4*y*z (j+52)*Z z i + 1/8*y*y*(16/25*z (j+57)-64/625)
    + runLevels z i j

theorem extra_price (p : ∀ l, 0 ≤ z l) (d : Data z i) (e : Data z j)
    (a : Slot.Data z i) (b : Slot.Data z j) (l : Merge.Counts z i j) :
    extra z i j ≤ extras z i j := by
  have v := mul_le_mul_of_nonneg_left l.right (mul_nonneg (p (i+30)) (p (j+30)))
  have w := mul_le_mul_of_nonneg_left l.blank (mul_nonneg (p (i+51)) (p (j+63)))
  have f := mul_nonneg (mul_self_nonneg (z (i+51))) (sq_nonneg (z (j+57)-8/25))
  dsimp only [extra,extras]
  rw [d.safe,d.tail,e.tail,d.late,d.early,← b.mass]
  linarith only [v,w,f,level_price p d a l]

end Paired

end
end HP3D.Profile.Compact
