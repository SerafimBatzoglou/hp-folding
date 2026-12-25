module

public import HP3D.CompactRateChecks
public import HP3D.CompactRatesAValue
public import HP3D.CompactRatesBValue
public import HP3D.CompactRatesCValue
public import HP3D.CompactRatesDValue

/-! Cover at least one match per twenty H's and isolate the remaining graph comparison. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Four

open Local.Batch.Quotient (observe)
open Runs.Strip.Detour.Library

def Solved (l b θ : ℝ) :=
  ∀ p : ArcId → ℝ, Flow p → Input (col p) l b →
    0 ≤ gap (col p) (l+1/20) b θ

theorem solvedA : Solved (164/1000) (270/1000) (29/40) := by
  intro p h t
  have a := RatesA.certificate t.nn t.ny h (RatesA.valid t)
    (RatesA.graph t) (RatesA.affine t)
  rw [RatesA.actual t] at a
  exact nonneg_of_mul_nonneg_right a (by norm_num [RatesA.scale])

theorem solvedB : Solved (270/1000) (350/1000) (27/50) := by
  intro p h t
  have a := RatesB.certificate t.nn t.ny h (RatesB.valid t)
    (RatesB.graph t) (RatesB.affine t)
  rw [RatesB.actual t] at a
  exact nonneg_of_mul_nonneg_right a (by norm_num [RatesB.scale])

theorem solvedC : Solved (350/1000) (400/1000) (27/50) := by
  intro p h t
  have a := RatesC.certificate t.nn t.ny h (RatesC.valid t)
    (RatesC.graph t) (RatesC.affine t)
  rw [RatesC.actual t] at a
  exact nonneg_of_mul_nonneg_right a (by norm_num [RatesC.scale])

theorem solvedD : Solved (400/1000) (612/1000) (19/50) := by
  intro p h t
  have a := RatesD.certificate t.nn t.ny h (RatesD.valid t)
    (RatesD.graph t) (RatesD.affine t)
  rw [RatesD.actual t] at a
  exact nonneg_of_mul_nonneg_right a (by norm_num [RatesD.scale])

theorem comparison {l b θ : ℝ} (sol : Solved l b θ) {p : ArcId → ℝ} (h : Flow p)
    (q : Adjusted.Original (observe (col p))) (v : 1/20 ≤ col p 4) (w : col p 4 ≤ 3/40)
    (lg : l ≤ col p 2) (gb : col p 2 ≤ b) (lo : 0 ≤ l) (hi : b ≤ 37/40) (k : 0 ≤ θ) :
    (observe (col p)).target ≤ score (col p) := by
  apply sub_nonneg.mp
  exact le_trans (sol p h (input h q lg gb v w)) (band h v w lo lg gb hi k)

theorem cutoff {p : ArcId → ℝ} (h : Flow p)
    (q : Adjusted.Interior (observe (col p))) (v : 1/20 ≤ col p 4) (w : col p 4 ≤ 3/40) :
    (observe (col p)).target ≤ score (col p) := by
  rcases le_total (col p 2) (270/1000) with l|l
  · exact comparison solvedA h q.short v w q.lower.le l (by norm_num) (by norm_num) (by norm_num)
  rcases le_total (col p 2) (350/1000) with s|s
  · exact comparison solvedB h q.short v w l s (by norm_num) (by norm_num) (by norm_num)
  rcases le_total (col p 2) (400/1000) with t|t
  · exact comparison solvedC h q.short v w s t (by norm_num) (by norm_num) (by norm_num)
  exact comparison solvedD h q.short v w t q.upper.le (by norm_num) (by norm_num) (by norm_num)

def Remaining := ∀ p : ArcId → ℝ, Flow p → DomainLeft (observe (col p)) →
  col p 4 < 1/20 → (observe (col p)).target ≤ score (col p)

theorem residual (r : Remaining) : Paired.Remaining := by
  intro p h z t a
  rcases lt_or_ge (col p 4) (1/20) with v|v
  · exact r p h z v
  exact cutoff h (a.resolve_left (not_lt.mpr v)) v t.le

theorem after_four (s : Verified (Train.bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ pending, Affine.Paid i) (r : Remaining) : ThreeQuarters :=
  Paired.after_paired s p w (residual r)

end Four

end
end HP3D.Profile.Compact
