module

public import HP3D.CompactCubics
public import HP3D.CompactCubicAValue
public import HP3D.CompactCubicBValue
public import HP3D.CompactCubicCValue

/-! The paired supports reduce the global problem to fewer than three matched longs per forty H's. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Paired

open Local.Batch.Quotient (observe)
open Runs.Strip.Detour.Library

def Solved (l b : ℝ) :=
  ∀ p : ArcId → ℝ, Flow p → Input (col p) l b →
    0 ≤ gap (col p) (l+3/40) (9/10-b) (factor b)

theorem solvedA : Solved (164/1000) (270/1000) := by
  intro p h t
  have a := CubicA.certificate t.nn t.ny h (CubicA.valid t)
    (CubicA.graph t) (CubicA.affine t)
  rw [CubicA.actual t] at a
  exact nonneg_of_mul_nonneg_right a (by norm_num [CubicA.scale])

theorem solvedB : Solved (270/1000) (400/1000) := by
  intro p h t
  have a := CubicB.certificate t.nn t.ny h (CubicB.valid t)
    (CubicB.graph t) (CubicB.affine t)
  rw [CubicB.actual t] at a
  exact nonneg_of_mul_nonneg_right a (by norm_num [CubicB.scale])

theorem solvedC : Solved (400/1000) (612/1000) := by
  intro p h t
  have a := CubicC.certificate t.nn t.ny h (CubicC.valid t)
    (CubicC.graph t) (CubicC.affine t)
  rw [CubicC.actual t] at a
  exact nonneg_of_mul_nonneg_right a (by norm_num [CubicC.scale])

theorem comparison {l b : ℝ} (sol : Solved l b) {p : ArcId → ℝ} (h : Flow p)
    (q : Adjusted.Original (observe (col p))) (v : 3/40 ≤ col p 4) (w : col p 4 ≤ 1/10)
    (lg : l ≤ col p 2) (gb : col p 2 ≤ b) (lo : 0 ≤ l) (hi : b ≤ 9/10) :
    (observe (col p)).target ≤ score (col p) := by
  apply sub_nonneg.mp
  exact le_trans (sol p h (input h q lg gb v w))
    (band h (q 2 (by decide +kernel)) w v lo lg gb hi)

theorem cutoff {p : ArcId → ℝ} (h : Flow p)
    (q : Adjusted.Interior (observe (col p))) (v : 3/40 ≤ col p 4) (w : col p 4 ≤ 1/10) :
    (observe (col p)).target ≤ score (col p) := by
  rcases le_total (col p 2) (270/1000) with l|l
  · exact comparison solvedA h q.short v w q.lower.le l (by norm_num) (by norm_num)
  rcases le_total (col p 2) (400/1000) with s|s
  · exact comparison solvedB h q.short v w l s (by norm_num) (by norm_num)
  exact comparison solvedC h q.short v w s q.upper.le (by norm_num) (by norm_num)

def Remaining := ∀ p : ArcId → ℝ, Flow p → DomainLeft (observe (col p)) →
  col p 4 < 3/40 → (col p 4 < 1/20 ∨ Adjusted.Interior (observe (col p))) →
  (observe (col p)).target ≤ score (col p)

theorem residual (r : Remaining) : Slot.Remaining := by
  intro p h z t a
  rcases lt_or_ge (col p 4) (3/40) with v|v
  · exact r p h z v a
  exact cutoff h (a.resolve_left (by linarith only [v])) v t.le

theorem after_paired (s : Verified (Train.bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ pending, Affine.Paid i) (r : Remaining) : ThreeQuarters :=
  Slot.after_slot s p w (residual r)

end Paired

end
end HP3D.Profile.Compact
