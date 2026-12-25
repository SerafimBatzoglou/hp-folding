module

public import HP3D.CompactIntervalCApply

/-! One matched long per ten H's suffices with the sheet and the adjusted price hypotheses. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Slot
open Local.Batch.Quotient (observe)
open Runs.Strip.Detour.Library

def Solved (l b : ℝ) :=
  ∀ z : ℕ → ℝ, Input z l b → z 315 ≤ z 29 → 0 ≤ gap z (l+1/10) (factor b)

theorem comparison {l b : ℝ} (sol : Solved l b) {p : ArcId → ℝ} (h : Flow p)
    (q : Adjusted.Original (observe (col p))) (v : 1/10 ≤ col p 4) (w : col p 4 ≤ 1/8)
    (lg : l ≤ col p 2) (gb : col p 2 ≤ b) (lo : 0 ≤ l) (hi : b ≤ 1) :
    (observe (col p)).target ≤ score (col p) := by
  have t := input h q lg gb v w
  have e := band h (q 2 (by decide +kernel)) w v lo lg gb hi
  apply sub_nonneg.mp
  refine le_trans ?_ e
  rcases le_total (col p 315) (col p 29) with r|r
  · exact sol _ t r
  rw [← gap_swap]
  exact sol _ t.swap r

theorem cutoff {p : ArcId → ℝ} (h : Flow p)
    (q : Adjusted.Interior (observe (col p))) (v : 1/10 ≤ col p 4) (w : col p 4 ≤ 1/8) :
    (observe (col p)).target ≤ score (col p) := by
  have a : Solved (164/1000) (270/1000) := fun _ => IntervalA.price
  have b : Solved (270/1000) (400/1000) := fun _ => IntervalB.price
  have c : Solved (400/1000) (612/1000) := fun _ => IntervalC.price
  rcases le_total (col p 2) (270/1000) with l|l
  · exact comparison a h q.short v w q.lower.le l (by norm_num) (by norm_num)
  rcases le_total (col p 2) (400/1000) with s|s
  · exact comparison b h q.short v w l s (by norm_num) (by norm_num)
  exact comparison c h q.short v w s q.upper.le (by norm_num) (by norm_num)

def Remaining := ∀ p : ArcId → ℝ, Flow p → DomainLeft (observe (col p)) →
  col p 4 < 1/10 → (col p 4 < 1/20 ∨ Adjusted.Interior (observe (col p))) →
  (observe (col p)).target ≤ score (col p)

theorem residual (r : Remaining) : Adjusted.Remaining := by
  intro p h z t a
  rcases lt_or_ge (col p 4) (1/10) with v|v
  · exact r p h z v a
  exact cutoff h (a.resolve_left (by linarith only [v])) v t.le

theorem after_slot (s : Verified (Train.bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ pending, Affine.Paid i) (r : Remaining) : ThreeQuarters :=
  Adjusted.after_adjustment s p w (residual r)

end Slot

end
end HP3D.Profile.Compact
