module

public import HP3D.SideCredit

/-! Do not credit any retired H twice. Removing a previous single-partner tip costs four ordered units, and its edges are recalculated explicitly. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Flank

variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {b : Chart} {f : Flags} {q : Token}

open Endcap Fund
variable {I J : Finset Ix} {B : Finset Site} (h : r+s.len ≤ a.length) (p : Ix → Prop)

def still (J : Finset Ix) := moving h p \ J
def bonus (I J : Finset Ix) : ℝ :=
  4*I.card + 6*J.card - 4*(moving h p ∩ J).card

theorem still_sub : still h p J ⊆ remain h p :=
  fun _ g => moving_sub h p (mem_sdiff.mp g).1

theorem recovered (d : ∀ i ∈ still h p J, moved i ∈ B \ s.plane) :
    Restored (still h p J) old moved Slide.retained upper s.plane B ((remain h p).image old) := by
  refine ⟨fun _ e => mem_image_of_mem old (still_sub h p e),d,?_,
    fun _ l => upper_in (mem_filter.mp (mem_filter.mp (mem_sdiff.mp l).1).1).2.1,
    fun i _ => regular i,fun i _ => Slide.recovered i,fun i _ => refund i,
    old_inj.injOn,moved_inj.injOn,fun i _ => different i,fun i _ j _ => no_reverse i j⟩
  intro i f
  have e := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp f).1).1).2
  have z : (remain h p).image old ⊆ Release.holes h := image_mono old (filter_subset ..)
  exact mem_sdiff.mpr ⟨retained_in e.1,fun q => Release.free_next h e (z q)⟩

theorem finite (ok : Reward h p I J) :
    let b := Profile.segment a r s.len
    7*(s.len:ℝ) + 2*positives b + (∑ i ∈ s.grid, Release.rebate h i) +
      (∑ i ∈ s.grid, saving h p i) +
      (∑ i ∈ Fund.inside s, share (remain h p) (still h p J) i) + bonus h p I J ≤
      2*value 6 b + (∑ i ∈ s.grid, s.pay a r i) + 36*s.w + 54*s.N := by
  obtain ⟨B,c,b,g⟩ := ok
  have e : remain h p ⊆ s.grid := (filter_subset ..).trans (filter_subset ..)
  have t := Swap.bound c (Profile.size h) e (still_sub h p) b (recovered h p g)
  have k : (still h p J).card + ((moving h p ∩ J).card:ℝ) = (moving h p).card := by
    exact_mod_cast card_sdiff_add_card_inter (moving h p) J
  dsimp only
  unfold bonus
  push_cast at t
  linarith only [Release.total_paid h,exact_cost h p,t,k,
    Fund.share_sum (remain h p) (still h p J) s]

end Flank
end
end HP3D.Lower.Patch
