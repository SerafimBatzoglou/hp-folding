module

public import HP3D.SideLedger

/-! The net payment uses six ordered contacts for a long side pair and two for a single. Only P-partner tips previously counted are deducted. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Side
open Way Bond Revision Extension

variable (p j q : Event)

def sideNet (z : Scene) := 6*flag j z - 4*flag (restrict j S) z
def net (z : Scene) := edges q z + sideNet j z
def kept (k : Bond) (z : Scene) :=
  Fund.money (Endcap.remain z.fits (mask p z))
    (Flank.still z.fits (mask p z) (activeSet j z.fits)) (z.i,(k.step.go z).i)
def share (z : Scene) :=
  Fund.share (Endcap.remain z.fits (mask p z))
    (Flank.still z.fits (mask p z) (activeSet j z.fits)) z.i
def paid (z : Scene) := refund z + savedCost p z + clip 6 (share p j) z
def certified := ∀ (s : Slide) (a : Gaps) (n : ℕ) (h : n+s.len ≤ a.length),
    Flank.Reward h (fun i => p ⟨s,a,n,h,i⟩) (activeSet q h) (activeSet j h)

theorem net_fixed : Fixed (net j q) := by
  have u : sideNet j = fun z => 6*flag j z + (-4)*flag (restrict j S) z := by
    funext z; unfold sideNet; ring
  unfold net
  rw [u]
  exact ((Fixed.flag q).scale 4).add (((Fixed.flag j).scale 6).add ((Fixed.flag _).scale (-4)))

theorem kept_fixed (k : Bond) : Fixed (kept p j k) :=
  ⟨2,by norm_num,fun z => by
    rw [kept,abs_of_nonneg (Fund.money_nonneg ..)]; exact money_le ..⟩

theorem share_fixed : Fixed (share p j) := by
  refine ⟨14,by norm_num,fun z => ?_⟩
  rw [share,abs_of_nonneg (Fund.share_nonneg ..),Fund.share]
  have b := money_le (Endcap.remain z.fits (mask p z))
    (Flank.still z.fits (mask p z) (activeSet j z.fits))
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (b _) (b _)) (by norm_num))
    (add_le_add (add_le_add (b _) (b _)) (b _))).trans (by norm_num)

theorem paid_fixed : Fixed (paid p j) :=
  (refund_fixed.add (Revision.cost_fixed p)).add ((share_fixed p j).clip 6)

theorem sum_flag {s : Slide} {a : Gaps} {n : ℕ} (h : n+s.len ≤ a.length) :
    (∑ i ∈ s.grid, flag j ⟨s,a,n,h,i⟩) = (activeSet j h).card := by
  simp only [activeSet,flag,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem net_le {s : Slide} {a : Gaps} {n : ℕ} (h : n+s.len ≤ a.length) :
    (∑ i ∈ s.grid, net j q ⟨s,a,n,h,i⟩) ≤
      Flank.bonus h (fun i => p ⟨s,a,n,h,i⟩) (activeSet q h) (activeSet j h) := by
  have t : Endcap.moving h (fun i => p ⟨s,a,n,h,i⟩) ∩ activeSet j h ⊆
      activeSet (restrict j S) h := by
    intro i d
    obtain ⟨a,b⟩ := mem_inter.mp d
    exact mem_filter.mpr ⟨(mem_filter.mp b).1,(mem_filter.mp b).2,
      (mem_filter.mp (mem_filter.mp a).1).2.2.2⟩
  simp only [net,sideNet,edges,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_flag]
  unfold Flank.bonus
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr (card_le_card t)]

end Side
end Scene
end
end HP3D.Profile
