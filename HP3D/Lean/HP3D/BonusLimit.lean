module

public import HP3D.BonusLedger

/-! Carry an additional ordered-contact field through the averaging and limiting argument. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Lower.Patch Filter Topology
namespace Scene
def Extra (p : Event) (b : Field) :=
  ∀ (s : Slide) (a : Gaps) (r : ℕ) (h : r+s.len ≤ a.length),
    ∃ n : ℕ, (∑ i ∈ s.grid, b ⟨s,a,r,h,i⟩) ≤ (n:ℝ) ∧ Swap.Reward h (fun i => p ⟨s,a,r,h,i⟩) n

def withBonus (p : Event) (b : Field) (z : Scene) := Revision.paid p z + b z
end Scene

namespace Sample
variable (t : Sample) {p : Scene.Event} {b : Scene.Field} (v : Scene.Extra p b)
include v

theorem extra_score (h : 6 ≤ t.n) (d : t.Shifts) :
    7*(t.len:ℝ) + 2*count Profile.positive t.a t.s t.len +
      (∑ i ∈ t.cells, Scene.withBonus p b (t.scene h d i)) ≤
      2*value 6 t.block + (∑ i ∈ t.cells, (t.sheet h d).pay t.a t.s i) +
        36*t.width + 54*t.n := by
  have l : (t.sheet h d).len = t.len := t.shape.symm
  have e' : t.s+(t.sheet h d).len ≤ t.a.length := by rw [l]; exact t.fits
  obtain ⟨n,m,o⟩ := v _ _ _ e'
  have z := Swap.finite e' _ o
  dsimp only at z
  have e : segment t.a t.s (t.sheet h d).len = t.block := by rw [l]; rfl
  rw [e] at z
  rw [(slice_counts (n:=t.len) t.fits).1]
  conv at z => lhs; lhs; lhs; lhs; lhs; lhs; rw [l]
  apply le_trans _ z
  simp only [Scene.withBonus,Scene.Revision.paid,sum_add_distrib,← add_assoc]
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

theorem extra_limit (h : 6 ≤ t.n) (g : t.GoodPairs) :
    7 + 2*t.overall Profile.positive ≤ 2*t.score +
      (neutral (pairPrice t.overall) - t.measure (Scene.withBonus p b)) + 509*(1/(t.n:ℝ)) := by
  let : Nonempty t.Shifts := ⟨t.emptyShifts⟩
  have e : expect (fun d : t.Shifts =>
      7*(t.len:ℝ) + 2*count Profile.positive t.a t.s t.len + (∑ i ∈ t.cells, Scene.withBonus p b (t.scene h d i))) ≤
      expect (fun d => 2*(value t.n t.block:ℝ) +
        (∑ i ∈ t.cells, (t.sheet h d).pay t.a t.s i) + 36*t.width + 54*t.n) := by
    apply expect.mono
    intro d
    have z := t.extra_score v h d
    have u : (value 6 t.block:ℝ) ≤ value t.n t.block := by exact_mod_cast monotone t.block h
    linarith only [z,u]
  rw [expect.add,expect.const,expect.add,expect.add,expect.add,expect.const,
    expect.const,expect.const] at e
  apply t.normalize
  rw [t.measure_eq h,mul_sub,mul_div_cancel₀ _ t.len_pos.ne',← expect.sum]
  have w : (t.n:ℝ) ≤ t.width := by exact_mod_cast t.width_ge
  linarith only [e,w,t.averaged h g,Nat.cast_nonneg (α:=ℝ) t.width]

end Sample

theorem Limit.extra (L : Limit) {r : Scene.Event} {b : Scene.Field} (v : Scene.Extra r b)
    (u : Scene.Fixed b) :
    7 + 2*L.rate positive + Scene.mean L Scene.refund + Scene.mean L (Scene.Revision.savedCost r) +
      Scene.mean L (Scene.Revision.share r) + Scene.mean L b ≤
      2*L.Q + Sample.neutral (pairPrice L.rate) := by
  have p : Tendsto (fun t => Sample.neutral (pairPrice t.overall)) L.net
      (𝓝 (Sample.neutral (pairPrice L.rate))) :=
    ((L.tends_pair false).add (L.tends_pair true)).div_const 2
  have e := le_of_tendsto_of_tendsto (((L.tends positive).const_mul 2).const_add 7)
    (((L.score_tends.const_mul 2).add (p.sub (Scene.tends L (f:=Scene.withBonus r b) ((Scene.Revision.paid_fixed r).add u)))).add
      (L.small_error.const_mul 509)) (by
      filter_upwards [tendsto_atTop.mp L.grows 6,L.good_pairs] with t h g
      exact t.extra_limit v h g)
  unfold Scene.withBonus at e
  rw [Scene.add L (Scene.Revision.paid_fixed r) u,Scene.Revision.paid_mean] at e
  linarith only [e]

end
end HP3D.Profile
