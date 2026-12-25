module

public import HP3D.SkewSize

/-! Pass the skew construction to the common limiting profile. The remaining physical bids in the run comparison are steep and ordinary strip. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Parse

theorem earns (L : Limit) : Earns L Bid.skew.money := by
  obtain ⟨V,v,pay⟩ := regular_pay (p:=Bid.skew.money) L Bid.skew.form.continues
  refine ⟨V,pay,?_⟩
  by_cases y : V ≤ L.Q
  · exact y
  obtain ⟨χ,p,h⟩ := rates v (lt_of_not_ge y)
  have := h.pos
  have pos : 0 < factor V := by unfold factor; positivity
  refine rate_bound (ε:=min (1/1000) (χ/100)) (K:=Sweep.coefficient V (factor V))
    (by positivity) (by unfold Sweep.coefficient; positivity) ?_
  intro δ a z
  obtain ⟨b,c⟩ := le_min_iff.mp z
  have g := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp L.grows
  have d : 0 < δ/2 := by positivity
  filter_upwards [h.width.long d,h.missing.long d,v.long a,
    h.accurate (show 0 < δ*χ/8 by positivity),tendsto_atTop.mp L.grows 1000,
    tendsto_atTop.mp g (40000/δ)] with t w' m' v' u' n' z'
  have k : 40000 ≤ δ*t.n := by rw [mul_comm,← div_le_iff₀ a]; exact z'
  obtain ⟨n,M,P,W,w,s,y',r',e,l,o,s',sl,f,ss,s₁,pr,j⟩ := dimensions a b c n' k w'
  have size := Sweep.length_eq t
  apply Sweep.recover pos.le size e a (by linarith only [k]) pr
  apply Scale.finite (n:=n) (p:=p) (W:=W) (w:=w) (s:=s)
  refine ⟨y',r',e,size,o,s',sl,a,h.prob,?_⟩
  intro i g r
  have money : (M:ℝ)*(V-δ) ≤ income Bid.skew.money (t.partWord i M) := by
    linarith only [(abs_le.mp (v' _ _ g l)).1]
  apply h.panel a (by linarith only [b]) (by omega)
    ((Parse.oriented ..).2.2.trans (t.size_part g)) ss s₁ (u' i M g r) f
  · cases r <;> simpa [orient,reverse_width] using (j i g).1
  · cases r <;> simpa [orient,reverse_width] using (j i g).2
  · cases r <;> simpa [orient,reverse_width] using w' _ _ g l
  · cases r <;> simpa [orient,reverse_gaps] using m' _ _ g l
  cases r <;> simpa [orient,reverse_income] using money

theorem remaining {L : Limit} (steep : Earns L Bid.steep.money)
    (strip : Earns L Bid.strip.money) : Physical menu L :=
  Depth.remaining (earns L) steep strip

theorem offer4 (L : Limit) : L.Achieves 4 := by
  obtain ⟨_,a,b⟩ := earns L
  have w := ((((((Runs.unit L).sub (Runs.gaps L)).scale 543).add ((groups L).scale 270)).add
    (((groups L).sub (trips L)).scale 15)).sub ((streaks L).scale 208)).scale (1/128)
  rw [Limit.Achieves,Stats.offer]
  refine le_trans ?_ ((w.compare a ?_).trans b)
  · exact le_of_eq (by ring)
  intro i hi
  have e := price i hi
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply]
  linarith only [e]

end

end HP3D.Profile.Runs.Skew
