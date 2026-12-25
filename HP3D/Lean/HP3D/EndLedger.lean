module

public import HP3D.EndCredit

/-! A restored site removes exactly its old cost. Count surviving contacts using the smaller deletion set. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Endcap
variable {s : Slide} {a : Gaps} {r k i : ℕ} {x u : ℤ} {t : Tier}

variable (h : r+s.len ≤ a.length) (p : Ix → Prop)

def saving (i : Ix) := if p i then Release.cost h i else 0

theorem exact_cost :
    (∑ i ∈ s.grid, Release.cost h i) - (∑ i ∈ s.grid, saving h p i) =
      18*((remain h p).card:ℝ) - 4*(moving h p).card := by
  rw [← sum_sub_distrib,remain,moving,Release.losses,Release.saves,filter_filter,filter_filter]
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases v : p i
  · simp [saving,v]
  simp only [saving,v,ite_false,not_false_eq_true,and_true,sub_zero,Release.cost]
  split_ifs <;> norm_num

theorem finite (ok : supported h p) :
    let b := Profile.segment a r s.len
    7*(s.len:ℝ) + 2*positives b + (∑ i ∈ s.grid, Release.rebate h i) +
      (∑ i ∈ s.grid, saving h p i) +
      (∑ i ∈ Fund.inside s, Fund.share (remain h p) (moving h p) i) ≤
      2*value 6 b + (∑ i ∈ s.grid, s.pay a r i) + 36*s.w + 54*s.N := by
  obtain ⟨B,c,b,g⟩ := ok
  have e : remain h p ⊆ s.grid := (filter_subset ..).trans (filter_subset ..)
  have u := Fund.bound c (Profile.size h) e (moving_sub h p) b (recovered_all h p g)
  dsimp only
  linarith only [Release.total_paid h,exact_cost h p,u,
    Fund.share_sum (remain h p) (moving h p) s]

end Endcap
end
end HP3D.Lower.Patch
