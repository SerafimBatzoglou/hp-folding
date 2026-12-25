module

public import HP3D.Transport

/-! Uniform bounds for the per-station payments in the physical ledger. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Lower.Patch
namespace Scene
def refund (z : Scene) := Release.rebate z.fits z.i
def edge (z : Scene) := Fund.share (Release.losses z.fits) (Release.saves z.fits) z.i
def paid := fun z => refund z + clip 6 edge z

theorem refund_fixed : Fixed refund := by
  have d (c : Prop) (u : Bool) : deduction c u ≤ 14 := by
    cases u <;> unfold deduction <;> split <;> norm_num [unitR]
  have b (x y u : Bool) (c p : Prop) : Patch.balance x y u c p ≤ 9 := by
    cases u <;> unfold Patch.balance <;> split_ifs <;> norm_num [unitR]
  refine ⟨23,by norm_num,fun z => ?_⟩
  rw [refund,abs_of_nonneg (Release.rebate_nonneg ..),Release.rebate]
  split
  · exact (add_le_add (d _ _) (b _ _ _ _ _)).trans (by norm_num)
  norm_num

theorem money_le (D W : Finset Ix) (e : Ix × Ix) : Fund.money D W e ≤ 2 := by
  have u (p : Prop) [Decidable p] : (if p then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
  have v (p : Prop) [Decidable p] : 0 ≤ (if p then (1:ℝ) else 0) := by split <;> norm_num
  unfold Fund.money
  split
  · unfold Fund.capacity Fund.original Fund.relocated Fund.spent
    exact (sub_le_self _ (v _)).trans ((sub_le_self _ (v _)).trans
      ((add_le_add (u _) (u _)).trans (by norm_num)))
  norm_num

theorem edge_fixed : Fixed edge := by
  refine ⟨14,by norm_num,fun z => ?_⟩
  rw [edge,abs_of_nonneg (Fund.share_nonneg ..),Fund.share]
  have b := money_le (Release.losses z.fits) (Release.saves z.fits)
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (b _) (b _)) (by norm_num))
    (add_le_add (add_le_add (b _) (b _)) (b _))).trans (by norm_num)

theorem paid_fixed : Fixed paid := refund_fixed.add (edge_fixed.clip _)

theorem paid_mean (L : Limit) : mean L paid = mean L refund + mean L edge := by
  unfold paid
  rw [add L refund_fixed (edge_fixed.clip _),clipped L _ edge_fixed]

end Scene
end
end HP3D.Profile
