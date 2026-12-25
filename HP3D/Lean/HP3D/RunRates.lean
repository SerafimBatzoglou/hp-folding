module

public import HP3D.RunStreaks

/-! Identify the limiting histogram mass, long run counts and completed HH requests on the trimmed flow. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

open History
def list (t : Sample) := sizes 1 t.block

def tally (f : ℕ → Bool) (t : Sample) := (list t).countP f
def normCount (u : Sample → ℕ) (t : Sample) : ℝ := (u t : ℝ) / t.len

variable (L : Limit)

theorem boundary (u : Sample → ℕ) (f : Test) (c : ℕ)
    (h : ∀ t : Sample, u t ≤ count f t.a t.s t.len + c ∧
      count f t.a t.s t.len ≤ u t + c) :
    Tendsto (normCount u) L.net (𝓝 (L.rate f)) := by
  have a := (L.tends f).sub (L.ends.const_mul (c:ℝ))
  have b := (L.tends f).add (L.ends.const_mul (c:ℝ))
  rw [mul_zero,sub_zero] at a
  rw [mul_zero,add_zero] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le a b
  · intro t
    simp only [Sample.overall,mean,normCount,← mul_div_assoc,mul_one,← sub_div]
    apply div_le_div_of_nonneg_right _ t.len_pos.le
    rw [sub_le_iff_le_add]
    exact_mod_cast (h t).2
  intro t
  simp only [Sample.overall,mean,normCount,← mul_div_assoc,mul_one,← add_div]
  apply div_le_div_of_nonneg_right _ t.len_pos.le
  exact_mod_cast (h t).1

theorem event_rate (f : ℕ → Bool) :
    Tendsto (normCount (tally f)) L.net (𝓝 (L.rate (event f))) := by
  apply boundary L _ _ 2
  intro t
  unfold tally list Sample.block
  have := approximate f t.a t.s t.len t.fits
  omega

theorem two_event (a : Gaps) (i : ℕ) :
    (decide (age a i = 2)) = (!prev a i && prev a (i-1)) := by
  rw [show decide (age a i = 2) = (nonsingle (age a i) && !active (age a i)) by
    apply Bool.eq_iff_iff.mpr
    simp [nonsingle,active]
    omega,prev_iff,two_back]
  cases prev a i <;> simp

theorem bigger (a : Gaps) (i : ℕ) :
    many (age a (i+1)) = (!positive a i && active (age a i)) := by
  rw [age]
  cases positive a i <;> simp [many,active]

theorem same_group : L.rate (event nonsingle) = L.stats.R := by
  change L.rate _ = L.rate start
  congr 1
  funext a i
  rw [event,prev_iff,Bool.and_comm]
  rfl

theorem same_active : L.rate (event active) = L.stats.R - L.stats.Y := by
  have r : L.rate (event active) = freq L (fun e => !pos e 4 && History.begins e) := by
    apply reads L _ _ 6
    intro a i
    rw [positive_at,start_at,event,two_back,start,show i+6-1=i+4+1 by omega,prev]
    simp only [prev]
    generalize positive a (i+6) = x
    change (!positive a (i+4) && (!positive a (i+5) && x)) = _
    cases x <;> cases positive a (i+4) <;> cases positive a (i+5) <;> rfl
  rw [r]
  simp only [Limit.stats]
  rw [(common L).2.1,eq_sub_iff_add_eq]
  unfold freq History.singleton
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  cases h : History.begins e <;> cases k : pos e 4 <;> simp [h,k]

theorem same_many : L.rate (event many) = L.stats.d := by
  simp only [Limit.stats]
  apply reads L (event many) longer 6
  intro a i
  rw [longer,positive_at,positive_at,start_at,event,bigger,two_back,start,
    show i+5-1=i+3+1 by omega,prev,prev,prev]
  change (!positive a (i+3) && !positive a (i+4) && (!positive a (i+5) && positive a (i+6))) = _
  cases positive a (i+3) <;> cases positive a (i+4) <;> cases positive a (i+5) <;>
    cases positive a (i+6) <;> rfl

theorem same_streak : L.rate firstTwo = L.stats.F := by
  simp only [Limit.stats]
  apply reads L firstTwo streak 6
  intro a i
  rw [streak,History.singleton,positive_at,start_at,firstTwo,ask,two_event,start,
    show i+6-1=i+4+1 by omega,prev,prev]
  change (memory a (i+6) && (positive a (i+4) && (!positive a (i+5) && positive a (i+6)))) = _
  cases memory a (i+6) <;> cases positive a (i+4) <;> cases positive a (i+5) <;>
    cases positive a (i+6) <;> rfl

theorem streak_rate :
    Tendsto (normCount (fun t => requests true (list t))) L.net (𝓝 L.stats.F) := by
  rw [← same_streak]
  apply boundary L _ _ 3
  intro t
  unfold list Sample.block
  have := approx_requests t.a t.s t.len t.fits
  omega

theorem active_rate :
    Tendsto (normCount (tally active)) L.net (𝓝 (L.stats.R - L.stats.Y)) := by
  rw [← same_active]
  exact event_rate L _

theorem many_rate :
    Tendsto (normCount (tally many)) L.net (𝓝 L.stats.d) := by
  rw [← same_many]
  exact event_rate L _

theorem groups_rate :
    Tendsto (normCount (tally nonsingle)) L.net (𝓝 L.stats.R) := by
  rw [← same_group]
  exact event_rate L _

theorem excess_rate :
    Tendsto (normCount (fun t => excess (list t))) L.net (𝓝 (1-L.stats.G-L.stats.R)) := by
  have g : Tendsto (fun t : Sample => t.overall positive) L.net (𝓝 L.stats.G) := L.tends _
  apply ((tendsto_const_nhds.sub g).sub (groups_rate L)).congr'
  apply Eventually.of_forall
  intro t
  have e : ((count positive t.a t.s t.len:ℝ) + (tally nonsingle t:ℝ) +
      excess (list t) : ℝ) = t.len := by
    rw [(slice_counts (n:=t.len) t.fits).1]
    exact_mod_cast (mass t.block).trans t.length
  simp only [Sample.overall,mean,normCount]
  rw [show (1:ℝ) = t.len/(t.len:ℝ) from (div_self t.len_pos.ne').symm,← sub_div,← sub_div]
  exact congrArg (· / (t.len:ℝ)) (by linarith only [e])

end
end HP3D.Profile.Runs
