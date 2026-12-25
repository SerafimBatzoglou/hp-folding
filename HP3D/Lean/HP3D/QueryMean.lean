module

public import HP3D.QueryError

/-! Joint event probabilities are products conditional on scan parity. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology
namespace Scene.Query

variable {l : List Query} {t : Sample}

def error (u : List Query) : ℝ := 4*u.length + 6*margin u + 5

theorem estimate (v : free l) (r : ready l t) (h : 6 ≤ t.n) :
    |t.measure (flag (occurs l)) - Sample.neutral (weight l t.overall)| ≤
      (error l/2)*(1/(t.n:ℝ)) := by
  have a := sum_le_sum (s:=t.cells) fun _ e => (abs_le.mp (cell_error v r h e)).1
  have b := sum_le_sum (s:=t.cells) fun _ e => (abs_le.mp (cell_error v r h e)).2
  simp only [sum_neg_distrib,sum_sub_distrib,sum_add_distrib,sum_const,t.cells_card,
    nsmul_eq_mul] at a b
  have g := bounds l t false
  have k := bounds l t true
  have u := t.parity (weight l t.overall) 1 (by norm_num) (by linarith only [g,k])
  have w := t.parity (fun b => -weight l t.overall b) 1 (by norm_num) (by linarith only [g,k])
  rw [sum_neg_distrib] at w
  have x : t.len*((2*l.length)*(1/(t.n:ℝ))) = 4*l.length*t.width := by
    have j : 0 < (t.n:ℝ) := by exact_mod_cast t.pos
    rw [t.shape]; push_cast; field_simp; ring
  have y : (error l/2)*(1/(t.n:ℝ)) = error l*t.width/t.len := by
    have j : 0 < (t.n:ℝ) := by exact_mod_cast t.pos
    have m : 0 < (t.width:ℝ) := by exact_mod_cast t.pos.trans_le t.width_ge
    rw [t.shape]; push_cast; field_simp
  rw [t.measure_eq h,y,div_sub' t.len_pos.ne',abs_div,
    abs_of_pos t.len_pos]
  unfold Sample.neutral at u w ⊢
  unfold error
  exact (div_le_div_iff_of_pos_right t.len_pos).mpr
    (abs_le.mpr ⟨by linarith only [a,w,x,t.strip_sum (margin l)],
      by linarith only [b,u,x,t.strip_sum (margin l)]⟩)

theorem formula (L : Limit) (v : free l) :
    prob L (occurs l) = Sample.neutral (weight l L.rate) := by
  have a : Tendsto (fun t : Sample => Sample.neutral (weight l t.overall))
      L.net (𝓝 (Sample.neutral (weight l L.rate))) :=
    ((cost L l false).add (cost L l true)).div_const 2
  have e := le_of_tendsto_of_tendsto (((tends L (Fixed.flag (occurs l))).sub a).abs)
    (L.small_error.const_mul (error l/2)) (by
      filter_upwards [good L l,tendsto_atTop.mp L.grows 6] with t g h
      exact estimate v g h)
  rw [mul_zero] at e
  exact sub_eq_zero.mp (abs_nonpos_iff.mp e)

end Scene.Query
end
end HP3D.Profile
