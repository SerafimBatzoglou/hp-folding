module

public import HP3D.Regular

/-! Long windows have the same rates as the whole sample, simultaneously. In particular there is no moving exceptional set of long windows. -/
@[expose] public section
namespace HP3D.Profile
open Finset Filter Topology
open scoped Classical
noncomputable section

theorem Sample.span_le (t : Sample) : t.span ≤ t.len := by
  have h : t.n ≤ arity t.n := by
    have h := t.pos
    unfold arity
    exact Nat.le_mul_of_pos_left _ (by positivity)
  exact Nat.mul_le_mul_right _ h

namespace Regular

variable {L : Limit} {u : Gaps → ℝ} {v : ℝ}

theorem long (a : Regular L u v) {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ t in L.net, ∀ b n : ℕ, b+n ≤ t.len → t.span ≤ n →
    |u (t.partWord b n) - n*v| ≤ δ*n := by
  obtain ⟨K,k,hk⟩ := a
  have p := half_pos h
  have x := L.small_error.const_mul K
  rw [mul_zero] at x
  filter_upwards [hk _ p,x.eventually (gt_mem_nhds p)] with t g j
  intro b n e d
  have r : (0:ℝ) < t.n := by exact_mod_cast t.pos
  change K * (1/(t.n:ℝ)) < δ/2 at j
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ r] at j
  have u : K*t.m ≤ δ/2*n := by
    have w := mul_le_mul_of_nonneg_right j.le (Nat.cast_nonneg (α:=ℝ) t.m)
    rw [mul_assoc,← Nat.cast_mul] at w
    exact w.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr d) p.le)
  exact (g _ _ e).trans (by linarith only [u])

theorem limit (a : Regular L u v) :
    Tendsto (fun t => u t.block / t.len) L.net (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro δ h
  filter_upwards [a.long (half_pos h)] with t g
  have e := g 0 t.len (by simp) t.span_le
  simp only [Sample.partWord,add_zero] at e
  change |u t.block-t.len*v| ≤ δ/2*t.len at e
  rw [Real.dist_eq,div_sub' t.len_pos.ne',abs_div,abs_of_pos t.len_pos,div_lt_iff₀ t.len_pos]
  exact e.trans_lt (mul_lt_mul_of_pos_right (half_lt_self h) t.len_pos)

theorem agrees (a : Regular L u v) {w : ℝ}
    (z : Tendsto (fun t => u t.block / t.len) L.net (𝓝 w)) : v = w :=
  tendsto_nhds_unique a.limit z

end Regular

namespace Runs

variable (L : Limit)

theorem regular_gaps : Regular L (fun a => positives a) L.stats.G := by
  apply Regular.of_count L positive positives 0
  intro a s n h
  simp [(slice_counts h).1]

theorem regular_event (f : ℕ → Bool) :
    Regular L (fun a => (sizes 1 a).countP f) (L.rate (event f)) := by
  apply Regular.of_count L _ _ 2
  intro a s n h
  have x := approximate f a s n h
  omega

theorem regular_groups :
    Regular L (fun a => (sizes 1 a).countP nonsingle) L.stats.R := by
  rw [← same_group]
  exact regular_event L _

theorem regular_requests : Regular L (fun a => requests true (sizes 1 a)) L.stats.F := by
  rw [← same_streak]
  apply Regular.of_count L _ _ 3
  intro a s n h
  have := approx_requests a s n h
  omega

theorem regular_excess :
    Regular L (fun a => excess (sizes 1 a)) (1-L.stats.G-L.stats.R) := by
  have e : (fun a => (excess (sizes 1 a):ℝ)) =
      fun a => (a.length:ℝ) - positives a - (sizes 1 a).countP nonsingle := by
    funext a
    have v : (positives a:ℝ) + (sizes 1 a).countP nonsingle + excess (sizes 1 a) =
        a.length := by exact_mod_cast mass a
    linarith only [v]
  rw [e]
  exact ((Regular.length L).sub (regular_gaps L)).sub (regular_groups L)

end Runs

end
end HP3D.Profile
