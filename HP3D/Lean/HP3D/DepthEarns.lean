module

public import HP3D.DepthLoss

/-! All twelve variable-depth bids are earned for every limiting profile. Only the skew, steep and ordinary strip families remain for the run comparison. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Tiles.Sweep
noncomputable section

theorem earns (L : Limit) (j : ℕ) (hj : j < 12) :
    Earns L (Bid.variableDepth j).money := by
  obtain ⟨V,v,pay⟩ := regular_pay (p:=(Bid.variableDepth j).money) L
    (Bid.variableDepth j).form.continues
  refine ⟨V,pay,?_⟩
  by_cases y : V ≤ L.Q
  · exact y
  obtain ⟨χ,p,h⟩ := rates hj v (lt_of_not_ge y)
  have := h.pos
  refine rate_bound (ε:=min (1/1000) (χ/100)) (K:=coefficient V 700)
    (by positivity) (by unfold coefficient; positivity) ?_
  intro δ a z
  obtain ⟨b,c⟩ := le_min_iff.mp z
  filter_upwards [h.scales hj v a b c,h.quality hj v a] with t u m
  obtain ⟨n,M,P,W,w,s,g,l⟩ := u
  have hi : (t.n:ℝ) ≤ t.span := Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ t.mpos)
  have big : 100 ≤ (t.span:ℝ)*χ := by
    linarith only [n,mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) t.n),
      mul_le_mul_of_nonneg_right hi h.pos.le]
  have r : Input t j χ V p δ t.width M P W w s := ⟨g,hj,h.pos,h.prob,a,
    by linarith only [b],big,length_eq t,t.width_span,fun i e => m _ _ e g.long⟩
  exact recover (by norm_num) r.large g.layout a n l r.finite

theorem remaining {L : Limit} (skew : Earns L Bid.skew.money)
    (steep : Earns L Bid.steep.money) (strip : Earns L Bid.strip.money) :
    Physical menu L :=
  physical skew steep strip (earns L)

end

end HP3D.Profile.Runs.Depth
