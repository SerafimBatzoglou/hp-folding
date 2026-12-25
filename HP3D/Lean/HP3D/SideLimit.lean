module

public import HP3D.SideRates

/-! Use the modified edge set and the net bonus in the finite sheet, then average over the same independent row offsets. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Lower.Patch Filter Topology
namespace Scene.Side
def account (p j q : Event) (z : Scene) := paid p j z + net j q z

theorem account_fixed (p j q : Event) : Fixed (account p j q) :=
  (paid_fixed p j).add (net_fixed j q)

theorem account_mean (L : Limit) (p j q : Event) : mean L (account p j q) =
    mean L refund + mean L (Revision.savedCost p) + mean L (share p j) + mean L (net j q) := by
  unfold account
  rw [add L (paid_fixed p j) (net_fixed j q)]
  unfold paid
  rw [add L (refund_fixed.add (Revision.cost_fixed p)) ((share_fixed p j).clip _),
    add L refund_fixed (Revision.cost_fixed p),clipped L _ (share_fixed p j)]
end Scene.Side

namespace Sample
variable (t : Sample) {p j q : Scene.Event} (v : Scene.Side.certified p j q)
include v

theorem side_score (h : 6 ≤ t.n) (d : t.Shifts) :
    7*(t.len:ℝ) + 2*count Profile.positive t.a t.s t.len +
      (∑ i ∈ t.cells, Scene.Side.account p j q (t.scene h d i)) ≤
      2*value 6 t.block + (∑ i ∈ t.cells, (t.sheet h d).pay t.a t.s i) +
        36*t.width + 54*t.n := by
  have l : (t.sheet h d).len = t.len := t.shape.symm
  have e' : t.s+(t.sheet h d).len ≤ t.a.length := by rw [l]; exact t.fits
  have m := Scene.Side.net_le p j q e'
  have z := Flank.finite e' _ (v _ _ _ e')
  dsimp only at z
  have e : segment t.a t.s (t.sheet h d).len = t.block := by rw [l]; rfl
  rw [e] at z
  rw [(slice_counts (n:=t.len) t.fits).1]
  conv at z => lhs; lhs; lhs; lhs; lhs; lhs; rw [l]
  apply le_trans _ z
  simp only [Scene.Side.account,Scene.Side.paid,sum_add_distrib,← add_assoc]
  refine add_le_add ?_ m
  apply add_le_add_right
  rw [Fund.inside,sum_filter]
  refine sum_le_sum (fun i _ => ?_)
  by_cases v : (t.sheet h d).deep i
  · rw [ite_eq_left v]
    unfold Scene.clip
    split
    · exact le_rfl
    exact Fund.share_nonneg ..
  have q : ¬Scene.inside 6 (t.scene h d i) := by
    intro u
    apply v
    change Scene.away (t.sheet h d) i 6 at u
    unfold Scene.away at u; unfold Slide.deep; omega
  rw [ite_eq_right v,Scene.clip,ite_eq_right q]

theorem side_limit (h : 6 ≤ t.n) (g : t.GoodPairs) :
    7 + 2*t.overall Profile.positive ≤ 2*t.score +
      (neutral (pairPrice t.overall) - t.measure (Scene.Side.account p j q)) + 509*(1/(t.n:ℝ)) := by
  let : Nonempty t.Shifts := ⟨t.emptyShifts⟩
  have e : expect (fun d : t.Shifts =>
      7*(t.len:ℝ) + 2*count Profile.positive t.a t.s t.len + (∑ i ∈ t.cells, Scene.Side.account p j q (t.scene h d i))) ≤
      expect (fun d => 2*(value t.n t.block:ℝ) +
        (∑ i ∈ t.cells, (t.sheet h d).pay t.a t.s i) + 36*t.width + 54*t.n) := by
    apply expect.mono
    intro d
    have z := t.side_score v h d
    have u : (value 6 t.block:ℝ) ≤ value t.n t.block := by exact_mod_cast monotone t.block h
    linarith only [z,u]
  rw [expect.add,expect.const,expect.add,expect.add,expect.add,expect.const,
    expect.const,expect.const] at e
  apply t.normalize
  rw [t.measure_eq h,mul_sub,mul_div_cancel₀ _ t.len_pos.ne',← expect.sum]
  have w : (t.n:ℝ) ≤ t.width := by exact_mod_cast t.width_ge
  linarith only [e,w,t.averaged h g,Nat.cast_nonneg (α:=ℝ) t.width]

end Sample

theorem Limit.side (L : Limit) {p j q : Scene.Event} (v : Scene.Side.certified p j q) :
    7 + 2*L.rate positive + Scene.mean L Scene.refund + Scene.mean L (Scene.Revision.savedCost p) +
      Scene.mean L (Scene.Side.share p j) + Scene.mean L (Scene.Side.net j q) ≤
      2*L.Q + Sample.neutral (pairPrice L.rate) := by
  have d : Tendsto (fun t => Sample.neutral (pairPrice t.overall)) L.net
      (𝓝 (Sample.neutral (pairPrice L.rate))) :=
    ((L.tends_pair false).add (L.tends_pair true)).div_const 2
  have e := le_of_tendsto_of_tendsto (((L.tends positive).const_mul 2).const_add 7)
    (((L.score_tends.const_mul 2).add (d.sub (Scene.tends L (Scene.Side.account_fixed p j q)))).add
      (L.small_error.const_mul 509)) (by
      filter_upwards [tendsto_atTop.mp L.grows 6,L.good_pairs] with t h g
      exact t.side_limit v h g)
  rw [Scene.Side.account_mean] at e
  linarith only [e]

end
end HP3D.Profile
