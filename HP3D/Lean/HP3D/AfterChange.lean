module

public import HP3D.EndLedger

/-! Local accounting after restoring an arbitrary set of reference stations. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Revision
variable (p : Event)
def valid := ∀ (s : Slide) (a : Gaps) (r : ℕ) (h : r+s.len ≤ a.length),
    Endcap.supported h (fun i => p ⟨s,a,r,h,i⟩)

def mask (z : Scene) := fun i => p {z with i := i}
def savedCost (z : Scene) := Endcap.saving z.fits (mask p z) z.i
def share (z : Scene) := Fund.share (Endcap.remain z.fits (mask p z))
  (Endcap.moving z.fits (mask p z)) z.i

def paid (z : Scene) := refund z + savedCost p z + clip 6 (share p) z

theorem cost_fixed : Fixed (savedCost p) := by
  refine ⟨18,by norm_num,fun z => ?_⟩
  unfold savedCost Endcap.saving Release.cost
  split_ifs <;> norm_num

theorem share_fixed : Fixed (share p) := by
  refine ⟨14,by norm_num,fun z => ?_⟩
  rw [share,abs_of_nonneg (Fund.share_nonneg ..),Fund.share]
  have b := money_le (Endcap.remain z.fits (mask p z)) (Endcap.moving z.fits (mask p z))
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (b _) (b _)) (by norm_num))
    (add_le_add (add_le_add (b _) (b _)) (b _))).trans (by norm_num)

theorem paid_fixed : Fixed (paid p) :=
  (refund_fixed.add (cost_fixed p)).add ((share_fixed p).clip 6)

theorem paid_mean (L : Limit) :
    mean L (paid p) = mean L refund + mean L (savedCost p) + mean L (share p) := by
  unfold paid
  rw [add L (refund_fixed.add (cost_fixed p)) ((share_fixed p).clip _),
    add L refund_fixed (cost_fixed p),clipped L _ (share_fixed p)]

theorem cost_at : ∀ᶠ z in bulk, erased z → p z →
    savedCost p z = if S z then 14 else 18 := by
  filter_upwards [interior] with z e a b
  have t : mask p z z.i := b
  have u : Release.removed z.fits z.i := .inr a
  simp only [savedCost,Endcap.saving,t,ite_true,Release.cost,u,Release.singly,e,
    show Release.lost z.fits z.i.1 z.i.2 from a,true_and,S,sees]
  by_cases d : z.s.lookup oneNext z.a z.r z.i.1 z.i.2 <;> norm_num [d]

end Revision

end Scene
end
end HP3D.Profile
