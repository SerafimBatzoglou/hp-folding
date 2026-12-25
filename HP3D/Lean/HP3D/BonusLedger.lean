module

public import HP3D.SwapCredit

/-! Allow any nonnegative number of further ordered contacts in the retained-site estimate. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Swap
variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {x u : ℤ} {t : Tier} {q : Token}

open Endcap Fund

theorem bound {D W : Finset Ix} {B : Finset Site} {n : ℕ} {s : Slide} {a : Gaps}
    (c : credit a B + 117520*(n:ℤ) ≤ 10*gain 6 a + 176280) (z : a.length = s.len)
    (d : D ⊆ s.grid) (e : W ⊆ D) (k : s.plane \ D.image old ⊆ B)
    (p : Restored W old moved Slide.retained upper s.plane B (D.image old)) :
    7*(s.len:ℝ) + 2*positives a + 4*W.card + total D W + n ≤
      2*value 6 a + 18*D.card + 36*(s.w+(s.N:ℝ)) := by
  have t : D.image old ⊆ s.plane := by rw [s.plane_eq]; exact image_mono old d
  have l := loss_identity t k (fun _ h => max_degree h)
  rw [card_image_of_injective _ old_inj] at l
  have := s.plane_min
  unfold credit gain price at c
  have g : 7*s.len + 2*positives a + volume (D.image old) + volume (B \ s.plane) +
      2*Lower.links (B \ s.plane) (s.plane \ D.image old) + n ≤
      2*value 6 a + 18*D.card + 36*(s.w+s.N) := by omega
  have r := Nat.cast_le (α:=ℝ) |>.mpr g
  push_cast at r
  linarith only [r,payment e p]

variable (h : r+s.len ≤ a.length) (p : Ix → Prop) {n : ℕ}

theorem finite (ok : Reward h p n) :
    let b := Profile.segment a r s.len
    7*(s.len:ℝ) + 2*positives b + (∑ i ∈ s.grid, Release.rebate h i) +
      (∑ i ∈ s.grid, saving h p i) +
      (∑ i ∈ Fund.inside s, Fund.share (remain h p) (moving h p) i) + n ≤
      2*value 6 b + (∑ i ∈ s.grid, s.pay a r i) + 36*s.w + 54*s.N := by
  obtain ⟨B,c,b,g⟩ := ok
  have e : remain h p ⊆ s.grid := (filter_subset ..).trans (filter_subset ..)
  have u := bound c (Profile.size h) e (moving_sub h p) b (recovered_all h p g)
  dsimp only
  linarith only [Release.total_paid h,exact_cost h p,u,
    Fund.share_sum (remain h p) (moving h p) s]


end Swap
end
end HP3D.Lower.Patch
