module

public import HP3D.SkewWindow

/-! Width and hole frequencies for a hypothetical limiting profile. An income above the optimum forces a positive column rate. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
variable {L : Limit} {V χ p : ℝ}

structure Rates (L : Limit) (χ p : ℝ) : Prop where
  pos : 0 < χ
  width : Regular L (fun a => cols a) χ
  missing : Regular L (fun a => gaps a) (χ*p)
  prob : 0 ≤ p ∧ p ≤ 1

theorem cost_le (a : Gaps) : income Bid.skew.money a ≤ 10*cols a := by
  have u : chain (sizes 1 a)+(sizes 1 a).countP nonsingle ≤ 2*cols a := by
    have t := counts (sizes 1 a) true
    rw [(measure ..).1] at t
    unfold cols chain
    omega
  have z := Nat.cast_le (α:=ℝ) |>.mpr u
  push_cast at z
  linarith only [z,money a,Nat.cast_nonneg (α:=ℝ) (chain (sizes 1 a)),
    Nat.cast_nonneg (α:=ℝ) ((sizes 1 a).countP nonsingle),
    Nat.cast_nonneg (α:=ℝ) ((sizes 1 a).countP active),
    Nat.cast_nonneg (α:=ℝ) (requests true (sizes 1 a))]

theorem rates (v : Regular L (income Bid.skew.money) V) (b : L.Q < V) :
    ∃ χ p, Rates L χ p := by
  obtain ⟨χ,w⟩ := Depth.rounded_rate (k:=2) (K:=2) (f:=width) L (by decide)
    fun m => ⟨(bounded m).1,by have := bounded m; omega⟩
  obtain ⟨u,g⟩ := Depth.bounded_rate L (K:=3) (f:=blank)
    fun m => Nat.lt_succ_of_le (bounded m).2.2.2
  have hi : V ≤ 10*χ := Depth.compare v (w.mul 10) cost_le
  have pos : 0 ≤ L.Q := L.score_exists.choose_spec.1.1
  have h : 0 < χ := by linarith only [hi,b,pos]
  have x := Depth.compare (Regular.zero L) g (by intros; positivity)
  have y := Depth.compare g w (fun a => Nat.cast_le.mpr (gaps_le a))
  exact ⟨χ,u/χ,h,w,by rw [mul_div_cancel₀ _ h.ne']; exact g,
    div_nonneg x h.le,(div_le_one h).mpr y⟩

theorem reverse_width (a : Gaps) : cols a.reverse=cols a := by
  simp [cols,Depth.collect,Parse.reverse,List.map_reverse]

theorem reverse_gaps (a : Gaps) : gaps a.reverse=gaps a := by
  simp [gaps,Depth.collect,Parse.reverse,List.map_reverse]

theorem reverse_income (a : Gaps) : income Bid.skew.money a.reverse=income Bid.skew.money a := by
  have t := money a.reverse
  have h := (Parse.oriented true a).1
  change requests true (sizes 1 a.reverse)=_ at h
  rw [h,Parse.reverse] at t
  simp only [chain,excess,List.map_reverse,List.sum_reverse,List.countP_reverse] at t
  have x := money a
  unfold chain excess at x
  linarith only [x,t]

end

end HP3D.Profile.Runs.Skew
