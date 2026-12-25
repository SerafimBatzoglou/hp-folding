module

public import HP3D.SliceCounts

/-! All limiting offers must be compared to a single attainable
bridge value Q. The signed upper estimate leaves at most 1/235040
of room per H on a putative obstruction. -/
@[expose] public section
namespace HP3D.Profile
open Filter Topology Lower

theorem monotone {k l : ℕ} (a : Gaps) (h : k ≤ l) : value k a ≤ value l a := by
  obtain ⟨p,u,r⟩ := attained k a
  rw [← r]
  exact le_value ⟨u.span,u.route,u.short.mono (Nat.mul_le_mul_right _ (by omega))⟩

namespace Sample

noncomputable def score (t : Sample) := (value t.n t.block : ℝ) / t.len

theorem len_pos (t : Sample) : 0 < (t.len : ℝ) := by exact_mod_cast t.positive

theorem score_bound (t : Sample) : t.score ∈ Set.Icc (0:ℝ) 6 := by
  obtain ⟨p,u,r⟩ := attained t.n t.block
  have h := hit_bound u
  rw [r,h_body,t.length] at h
  unfold score
  exact ⟨by positivity,(div_le_iff₀ t.len_pos).mpr (by exact_mod_cast h)⟩

theorem signed (t : Sample) :
    235040*t.score + 87780*t.overall Profile.positive + 130140*t.overall start +
      133920*t.overall long ≤ 881401 + 176280*(1/(t.len:ℝ)) := by
  obtain ⟨g,l,r⟩ := slice_counts (n:=t.len) t.fits
  rw [show segment t.a t.s t.len = t.block from rfl] at g l r
  have e : 10*gain t.n t.block < (t.len : ℤ) := t.low
  have s := (starts_bound (prev t.a t.s) t.block).1
  have u : 235040*value t.n t.block + 87780*count Profile.positive t.a t.s t.len +
      130140*count start t.a t.s t.len + 133920*count long t.a t.s t.len ≤
      881401*t.len + 176280 := by
    rw [g,l,r]
    unfold gain price at e
    rw [t.length] at e
    omega
  simp only [score,overall,mean,← mul_div_assoc,← add_div,mul_one]
  rw [← sub_le_iff_le_add,← sub_div,div_le_iff₀ t.len_pos,sub_le_iff_le_add]
  exact_mod_cast u

theorem linear (t : Sample) (h : 4 ≤ t.n) :
    35 + 12*t.overall Profile.positive ≤
      12*t.score + 9*t.overall missed + 1438*(1/(t.len:ℝ)) ∧
    149 + 50*t.overall Profile.positive ≤
      50*t.score + 60*t.overall missed + 4402*(1/(t.len:ℝ)) := by
  obtain ⟨a,b⟩ := inherited (n:=t.len) t.fits
  rw [show segment t.a t.s t.len = t.block from rfl] at a b
  have k := monotone t.block h
  have u : 35*t.len + 12*count Profile.positive t.a t.s t.len ≤
      12*value t.n t.block + 9*count missed t.a t.s t.len + 1438 := by omega
  have v : 149*t.len + 50*count Profile.positive t.a t.s t.len ≤
      50*value t.n t.block + 60*count missed t.a t.s t.len + 4402 := by omega
  simp only [score,overall,mean,← mul_div_assoc,← add_div,mul_one]
  constructor
  · rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ t.len_pos,le_sub_iff_add_le]
    exact_mod_cast u
  rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ t.len_pos,le_sub_iff_add_le]
  exact_mod_cast v

theorem six (t : Sample) (h : 4 ≤ t.n) :
    8 + 3*t.overall Profile.positive ≤ 3*t.score + 94*(1/(t.len:ℝ)) := by
  have g : count Profile.positive t.a t.s t.len = positives t.block :=
    (slice_counts t.fits).1
  have a := all_score t.block
  rw [t.length] at a
  have := monotone t.block h
  have u : 8*t.len + 3*count Profile.positive t.a t.s t.len ≤
      3*value t.n t.block + 94 := by omega
  simp only [score,overall,mean,← mul_div_assoc,← add_div,mul_one]
  rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ t.len_pos,le_sub_iff_add_le]
  exact_mod_cast u

end Sample

def matched : Test := fun a i => long a i && Scan.used (Scan.left a) i

theorem partition (a : Gaps) (s n : ℕ) :
    count missed a s n + count matched a s n = count long a s n := by
  rw [count,count,count,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases w : Scan.used (Scan.left a) (s+j) <;> simp [matched,missed,Scan.miss,long,w]

namespace Limit
variable (L : Limit)

theorem score_exists : ∃ v ∈ Set.Icc (0:ℝ) 6, Tendsto Sample.score L.net (𝓝 v) :=
  L.converge Sample.score_bound

noncomputable def Q := L.score_exists.choose
theorem score_tends : Tendsto Sample.score L.net (𝓝 L.Q) :=
  L.score_exists.choose_spec.2

theorem ends : Tendsto (fun t => 1/(t.len:ℝ)) L.net (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat.comp L.large

theorem signed :
    235040*L.Q + 87780*L.rate positive + 130140*L.rate start +
      133920*L.rate long ≤ 881401 := by
  have h := le_of_tendsto_of_tendsto
    ((((L.score_tends.const_mul 235040).add ((L.tends positive).const_mul 87780)).add
      ((L.tends start).const_mul 130140)).add ((L.tends long).const_mul 133920))
    ((L.ends.const_mul 176280).const_add 881401)
    (Eventually.of_forall Sample.signed)
  simpa using h

theorem offer33 :
    35 + 12*L.rate positive ≤ 12*L.Q + 9*L.rate missed := by
  have h := le_of_tendsto_of_tendsto (((L.tends positive).const_mul 12).const_add 35)
    (((L.score_tends.const_mul 12).add ((L.tends missed).const_mul 9)).add
      (L.ends.const_mul 1438)) ((tendsto_atTop.mp L.grows 4).mono fun t e =>
        (Sample.linear t e).1)
  simpa using h

theorem offer34 :
    149 + 50*L.rate positive ≤ 50*L.Q + 60*L.rate missed := by
  have h := le_of_tendsto_of_tendsto (((L.tends positive).const_mul 50).const_add 149)
    (((L.score_tends.const_mul 50).add ((L.tends missed).const_mul 60)).add
      (L.ends.const_mul 4402)) ((tendsto_atTop.mp L.grows 4).mono fun t e =>
        (Sample.linear t e).2)
  simpa using h

theorem six : 8 + 3*L.rate positive ≤ 3*L.Q := by
  have h := le_of_tendsto_of_tendsto (((L.tends positive).const_mul 3).const_add 8)
    ((L.score_tends.const_mul 3).add (L.ends.const_mul 94))
    ((tendsto_atTop.mp L.grows 4).mono fun t e => Sample.six t e)
  simpa using h

theorem split_long : L.rate missed + L.rate matched = L.rate long := by
  apply tendsto_nhds_unique _ (L.tends long)
  apply ((L.tends missed).add (L.tends matched)).congr'
  apply Eventually.of_forall
  intro t
  simp only [Sample.overall,mean,← add_div,← Nat.cast_add,partition]

theorem band : 968460*L.rate positive + 390420*L.rate start +
    401760*L.rate matched ≤ 629963 := by
  linarith only [L.signed,L.six,L.offer33,L.split_long]

theorem upper : L.rate positive < 65048/100000 := by
  linarith only [L.band,(L.rate_bounds start).1,(L.rate_bounds matched).1]

end Limit
end HP3D.Profile
