module

public import HP3D.ExtraSum

/-! All the credits of SLIDE (2) at a common limiting profile. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Way Filter Topology

namespace Sample
variable (t : Sample)

theorem extra_averaged (h : 6 ≤ t.n) (g : t.GoodExtra) :
    t.len*neutral (extraPrice t.overall) ≤
      expect (fun d => ((t.sheet h d).extra t.a t.s:ℝ)) + 299*t.width := by
  have e := t.parity (fun b => -extraPrice t.overall b) 7 (by norm_num)
    (by linarith only [t.price_unit true,t.price_unit false])
  rw [sum_neg_distrib] at e
  have a := sum_le_sum (s:=t.cells) fun i _ => t.rate_earned h g i
  rw [sum_add_distrib,sum_add_distrib,sum_const,cells_card,nsmul_eq_mul,← mul_sum] at a
  have z : t.len*(48*(1/(t.n:ℝ))) = 96*t.width := by
    have j : 0 < (t.n:ℝ) := by exact_mod_cast t.pos
    rw [t.shape]; push_cast; field_simp; ring
  simp only [← t.earned_sum,expect.sum]
  unfold neutral at e ⊢
  linarith only [a,z,e,t.margin_sum]

theorem all_lines (h : 6 ≤ t.n) (g : t.GoodPairs) (k : t.GoodExtra) :
    7 + 2*t.overall Profile.positive ≤ 2*t.score +
      (neutral (pairPrice t.overall) - neutral (extraPrice t.overall)) + 659*(1/(t.n:ℝ)) := by
  let : Nonempty t.Shifts := ⟨t.emptyShifts⟩
  have e : expect (fun d : t.Shifts =>
      7*(t.len:ℝ) + 2*count Profile.positive t.a t.s t.len + (t.sheet h d).extra t.a t.s) ≤
      expect (fun d => 2*(value t.n t.block:ℝ) +
        (∑ i ∈ t.cells, (t.sheet h d).pay t.a t.s i) + 36*t.width + 54*t.n) := by
    apply expect.mono
    intro d
    have l : (t.sheet h d).len = t.len := t.shape.symm
    have z := extra_score (s:=t.sheet h d) (a:=t.a) (r:=t.s) (by rw [l]; exact t.fits)
    dsimp only at z
    rw [l,← (slice_counts (n:=t.len) t.fits).1] at z
    change 7*(t.len:ℝ) + 2*count Profile.positive t.a t.s t.len + (t.sheet h d).extra t.a t.s ≤
      2*value 6 t.block + (∑ i ∈ t.cells, (t.sheet h d).pay t.a t.s i) +
        36*t.width + 54*t.n at z
    have u : (value 6 t.block:ℝ) ≤ value t.n t.block := by exact_mod_cast monotone t.block h
    linarith only [z,u]
  rw [expect.add,expect.const,expect.add,expect.add,expect.add,expect.const,
    expect.const,expect.const] at e
  apply t.normalize
  have w : (t.n:ℝ) ≤ t.width := by exact_mod_cast t.width_ge
  linarith only [e,w,t.averaged h g,t.extra_averaged h k,Nat.cast_nonneg (α:=ℝ) t.width]

end Sample

namespace Limit
variable (L : Limit)

theorem good_extra : ∀ᶠ t in L.net, t.GoodExtra := by
  have g (b : Bool) : ∀ᶠ t in L.net, t.Good (oriented b reserved) ∧
      t.Good (oriented b (lead false)) ∧ t.Good (oriented b (lead true)) :=
    (L.small _).and ((L.small _).and (L.small _))
  filter_upwards [g false,g true] with t f h b
  cases b
  · exact ⟨f.1,by rintro (_|_); exact f.2.1; exact f.2.2⟩
  exact ⟨h.1,by rintro (_|_); exact h.2.1; exact h.2.2⟩

theorem tends_extra (b : Bool) :
    Tendsto (fun t => extraPrice t.overall b) L.net (𝓝 (extraPrice L.rate b)) := by
  have e (d : Bool) : Tendsto (fun t => vPrice t.overall d b) L.net
      (𝓝 (vPrice L.rate d b)) :=
    (L.tends _).mul ((L.tends _).mul (L.tends _))
  have f (w : Way) : Tendsto (fun t => fPrice t.overall w b) L.net
      (𝓝 (fPrice L.rate w b)) :=
    (L.tends _).mul ((L.tends _).mul ((L.tends _).mul (L.tends _)))
  exact (((((e false).const_mul 2).add ((e true).const_mul 2)).add (f flat)).add
    (f tilt)).add (f high)

theorem slide :
    7 + 2*L.rate positive ≤ 2*L.Q +
      (Sample.neutral (pairPrice L.rate) - Sample.neutral (extraPrice L.rate)) := by
  have p : Tendsto (fun t => Sample.neutral (pairPrice t.overall)) L.net
      (𝓝 (Sample.neutral (pairPrice L.rate))) :=
    ((L.tends_pair false).add (L.tends_pair true)).div_const 2
  have u : Tendsto (fun t => Sample.neutral (extraPrice t.overall)) L.net
      (𝓝 (Sample.neutral (extraPrice L.rate))) :=
    ((L.tends_extra false).add (L.tends_extra true)).div_const 2
  have e := le_of_tendsto_of_tendsto (((L.tends positive).const_mul 2).const_add 7)
    (((L.score_tends.const_mul 2).add (p.sub u)).add (L.small_error.const_mul 659)) (by
      filter_upwards [tendsto_atTop.mp L.grows 6,L.good_pairs,L.good_extra] with t h g k
      exact t.all_lines h g k)
  simpa using e

/-- Closed score in nonconsecutive contact units per H. -/
def slideValue (r : Test → ℝ) :=
  let μ := r positive + r matched
  let a b := r (oriented b firstD)
  let u b := r (oriented b (lead true))
  7/2 + r positive - 9*r missed*μ +
    (r (oriented false singleD) + r (oriented true singleD))*μ +
    9/4*(r (oriented false doubleD)*r (oriented true doubleM) +
      r (oriented true doubleD)*r (oriented false doubleM)) +
    μ*(a false*a true + u false*u true) +
    μ^2*(a false^2 + a true^2 + a false*a true)/2

theorem slide_value : slideValue L.rate ≤ L.Q := by
  have e := L.slide
  simp only [Sample.neutral,pairPrice,priceAt,duo,extraPrice,bonus,vPrice,fPrice,
    L.same_miss,L.same_reserved,Bool.not_false,Bool.not_true,show lead false = firstD by rfl,
    show flat ≠ high by decide,show tilt ≠ high by decide,ite_true,ite_false] at e
  unfold slideValue
  linarith only [e]

end Limit
end
end HP3D.Profile
