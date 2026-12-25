module

public import HP3D.CompactSixShift

/-! Even streaks, and both the short and full lists of additional payments. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Six

variable {z : ℕ → ℝ} {i j u w : ℕ} {ρ : ℝ}

def even (z : ℕ → ℝ) (i j : ℕ) :=
  let μ := z 2+z 4
  let L := 1-μ-Clear.group z i
  let a := z (i+187)
  let b := z (i+199)
  let c := z (i+203)
  5/4*((z (i+71)-a)*(z (j+194)+L*z (j+196)) +
    a*(z (j+195)+L*z (j+197)) + (b-c)*(z (j+210)+L*z (j+212)) +
    c*(z (j+211)+L*z (j+213)) + (a-b)*μ*z (j+206) +
    b*(z (j+205)+z (j+208)+μ*z (j+207)) + (z (i+73)-a-b)*z (j+209))

theorem even_lower (p : ∀ k, 0 ≤ z k) (d : Data z i u)
    (s : Slot.Data z i) (e : Merge.Counts z i j) : even z i j ≤ streak z i j := by
  have g : 1-(z 2+z 4)-Clear.group z i ≤ z (i+33) := by
    unfold Clear.group
    linarith only [e.separated]
  have t (a b : ℕ) := mul_le_mul_of_nonneg_left g (mul_nonneg (p (i+a)) (p (j+b)))
  dsimp only [even,streak]
  rw [d.threeCopy,d.fourCopy,← s.mass,d.fiveCopy,
    show z (i+71)-z (i+187) = z (i+36) by linarith only [d.three],
    show z (i+187)-z (i+199) = z (i+44) by linarith only [d.four],
    show z (i+199)-z (i+203) = z (i+202) by linarith only [d.five],
    show z (i+73)-z (i+187)-z (i+199) = z (i+201) by linarith only [d.rest]]
  linarith only [t 36 196,t 187 197,t 202 212,t 203 213]

theorem streak_nonneg (p : ∀ k, 0 ≤ z k) (i j : ℕ) : 0 ≤ streak z i j := by
  unfold streak
  repeat' first | apply mul_nonneg | apply add_nonneg | exact p _ | norm_num

theorem shift_nonneg (p : ∀ k, 0 ≤ z k) (u w k : ℕ) : 0 ≤ shift z u w k := by
  unfold shift
  repeat' first | apply mul_nonneg | apply add_nonneg | exact p _ | norm_num

def additions (full : Bool) (z : ℕ → ℝ) (i j w : ℕ) (t s y b ρ : ℝ) :=
  pureH z i j t + pureK z i j s y b + windows z i j +
    (if full then even z i j + shifted z i j w ρ else short z i j w ρ)

theorem additions_lower (full : Bool) (t s y : ℝ) {b : ℝ} (p : ∀ k, 0 ≤ z k)
    (r : Range (Local.Batch.Quotient.observe z)) (d : Paired.Data z i) (e : Paired.Data z j)
    (a : Data z i u) (c : Data z j w) (f : Slot.Data z i) (h : Merge.Counts z i j)
    (l : z 1 = z (i+29)+z (i+26)) (m : z 1 = z (j+29)+z (j+26))
    (x : Slot.End z i j) (g : Slot.End z j i) (v : z 1+z 4 ≤ 271/1000) (bg : z 2 ≤ b)
    (p0 : 0 ≤ ρ) (p1 : ρ ≤ 1/4) :
    additions full z i j w t s y b ρ ≤ extra z i j u w := by
  have q := rate_pos p x g v p0 p1
  have A := on_H t p d e a l m v
  have B := on_K s y p r d e c g l v bg
  have C := on_windows p a j
  unfold additions extra
  cases full
  · simp only [Bool.false_eq_true,ite_false]
    linarith only [A,B,C,short_lower p a c q,streak_nonneg p i j,
      shift_nonneg p u w 604,shift_nonneg p u w 610]
  simp only [ite_true]
  linarith only [A,B,C,even_lower p a f h,all_lower p a c q]

end Six

end
end HP3D.Profile.Compact
