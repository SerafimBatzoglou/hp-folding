module

public import HP3D.GridAverage

/-! Line one of SLIDE (2) after passing to the common limit. -/
@[expose] public section
namespace HP3D.Profile
open Filter Topology Lower Lower.Slide Finset
noncomputable section

namespace Sample
variable (t : Sample)

/-- Convert any width-sized boundary loss into a vanishing rate. -/
theorem normalize (p c : ℝ) (e :
    7*(t.len:ℝ) + 2*count Profile.positive t.a t.s t.len ≤
      2*value t.n t.block + t.len*p + (2*c)*t.width) :
    7 + 2*t.overall Profile.positive ≤ 2*t.score + p + c*(1/(t.n:ℝ)) := by
  have eq : c*(1/(t.n:ℝ)) = (2*c)*t.width/(t.len:ℝ) := by
    rw [← mul_div_assoc,mul_one,div_eq_div_iff (by exact_mod_cast t.pos.ne' : (t.n:ℝ) ≠ 0)
      t.len_pos.ne',t.shape]; push_cast; ring
  rw [eq,score,overall,mean,← mul_div_assoc,← mul_div_assoc]
  have g := (div_le_div_iff_of_pos_right t.len_pos).mpr e
  rw [add_div,add_div,add_div,mul_div_cancel_right₀ _ t.len_pos.ne',
    mul_div_cancel_left₀ _ t.len_pos.ne'] at g
  exact g

theorem paired (h : 6 ≤ t.n) (g : t.GoodPairs) :
    7 + 2*t.overall Profile.positive ≤
      2*t.score + neutral (pairPrice t.overall) + 509*(1/(t.n:ℝ)) := by
  let : Nonempty t.Shifts := ⟨t.emptyShifts⟩
  have e : expect (fun _ : t.Shifts =>
      7*(t.len:ℝ) + 2*count Profile.positive t.a t.s t.len) ≤
      expect (fun d => 2*(value t.n t.block:ℝ) +
        (∑ i ∈ t.cells, (t.sheet h d).pay t.a t.s i) + 36*t.width + 54*t.n) := by
    apply expect.mono
    intro d
    have l : (t.sheet h d).len = t.len := t.shape.symm
    have z := paired_score (s:=t.sheet h d) (a:=t.a) (r:=t.s) (by rw [l]; exact t.fits)
    dsimp only at z
    rw [l,← (slice_counts (n:=t.len) t.fits).1] at z
    change 7*(t.len:ℝ) + 2*count Profile.positive t.a t.s t.len ≤
      2*value 6 t.block + (∑ i ∈ t.cells, (t.sheet h d).pay t.a t.s i) +
        36*t.width + 54*t.n at z
    have u : (value 6 t.block:ℝ) ≤ value t.n t.block := by exact_mod_cast monotone t.block h
    linarith only [z,u]
  rw [expect.const,expect.add,expect.add,expect.add,expect.const,expect.const,expect.const] at e
  apply t.normalize
  have w : (t.n:ℝ) ≤ t.width := by exact_mod_cast t.width_ge
  linarith only [e,w,t.averaged h g]

end Sample

namespace Limit
variable (L : Limit)

theorem good_pairs : ∀ᶠ t in L.net, t.GoodPairs := by
  have g (b : Bool) : ∀ᶠ t in L.net, t.Good (oriented b missed) ∧
      t.Good (oriented b reserved) ∧ t.Good (oriented b singleD) ∧
      t.Good (oriented b doubleD) ∧ t.Good (oriented b doubleM) :=
    (L.small _).and ((L.small _).and ((L.small _).and ((L.small _).and (L.small _))))
  filter_upwards [g false,g true] with t f h b
  cases b <;> assumption

theorem tends_pair (b : Bool) :
    Tendsto (fun t => pairPrice t.overall b) L.net (𝓝 (pairPrice L.rate b)) := by
  have e (f g : Test) : Tendsto (fun t => duo t.overall b f g) L.net
      (𝓝 (duo L.rate b f g)) := (L.tends _).mul (L.tends _)
  exact (((e missed reserved).const_mul 18).sub ((e singleD reserved).const_mul 4)).sub
    ((e doubleD doubleM).const_mul 9)

theorem paired :
    7 + 2*L.rate positive ≤ 2*L.Q + Sample.neutral (pairPrice L.rate) := by
  have p : Tendsto (fun t => Sample.neutral (pairPrice t.overall)) L.net
      (𝓝 (Sample.neutral (pairPrice L.rate))) :=
    ((L.tends_pair false).add (L.tends_pair true)).div_const 2
  have e := le_of_tendsto_of_tendsto (((L.tends positive).const_mul 2).const_add 7)
    (((L.score_tends.const_mul 2).add p).add (L.small_error.const_mul 509)) (by
      filter_upwards [tendsto_atTop.mp L.grows 6,L.good_pairs] with t h u
      exact t.paired h u)
  simpa using e

/-- In geometric contact units, relative to the basic transverse
estimate, the single-successor and paired-miss credits add. -/
theorem slide_pairs :
    7/2 + L.rate positive - 9*L.rate missed*(L.rate positive+L.rate matched) +
        (L.rate (oriented false singleD)+L.rate (oriented true singleD)) *
          (L.rate positive+L.rate matched) +
        9/4 * (L.rate (oriented false doubleD)*L.rate (oriented true doubleM) +
          L.rate (oriented true doubleD)*L.rate (oriented false doubleM)) ≤ L.Q := by
  have e := L.paired
  simp only [Sample.neutral,pairPrice,priceAt,duo,L.same_miss,L.same_reserved,
    Bool.not_false,Bool.not_true] at e
  linarith only [e]

end Limit
end
end HP3D.Profile
