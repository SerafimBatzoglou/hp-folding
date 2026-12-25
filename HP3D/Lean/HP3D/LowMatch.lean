module

public import HP3D.CompactGoal

/-! A replacement test for offer 32. Only the bad-profile implication is needed. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Stats

def mix (z : Stats) := z.returnPrice 443707 414674 207191 0 0 0
def base (z : Stats) := 7/2 + z.G - z.target

variable (z : Stats)

theorem margin (g : z.G ≤ 1) (l : 0 ≤ z.x+z.v)
    (low : z.mix < z.target) :
    76/1000000 + 777/1000*(z.x+z.v) < z.base := by
  unfold mix returnPrice at low
  unfold base
  unfold target U at low ⊢
  linarith only [low,g,l]

theorem small (g : z.G ∈ Set.Icc (0:ℝ) 1) (r : z.R ∈ Set.Icc (0:ℝ) 1)
    (strip : z.offer 2 < z.target) (high : z.target ≤ z.offer 32) :
    z.x < 52/1000 := by
  simp only [offer] at strip high
  unfold target U at strip high
  linarith only [strip,high,g.1,r.1,g.2,r.2]

structure Region : Prop where
  lower : 85/1000000 < z.x
  upper : z.x < 52/1000
  width : z.G + 11/100*z.v + 61/100*z.R < 244/1000
  surplus : 76/1000000 + 777/1000*(z.x+z.v) < z.base
  cost : z.base < 9*z.x*(z.G+z.v)

theorem region (g : z.G ∈ Set.Icc (0:ℝ) 1) (r : z.R ∈ Set.Icc (0:ℝ) 1)
    (x : 0 ≤ z.x) (v : 0 ≤ z.v) (strip : z.offer 2 < z.target)
    (high : z.target ≤ z.offer 32) (low : z.mix < z.target)
    (cost : z.base < 9*z.x*(z.G+z.v)) : z.Region := by
  have m := z.margin g.2 (add_nonneg x v) low
  have u := z.small g r strip high
  refine ⟨?_,u,?_,m,cost⟩
  · by_contra! e
    have b : z.base < 9*(85/1000000)*(z.G+z.v) :=
      cost.trans_le (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left e (by norm_num)) (add_nonneg g.1 v))
    have a := b
    unfold base target U at a
    have k : 777/1000 ≤ 9*(z.G+z.v) := by
      by_contra! h
      linarith only [cost,m,v,mul_le_mul_of_nonneg_right h.le x]
    have w := mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr k)
    linarith only [a,m,cost,w,x,v,r.1]
  have k : 57/100 ≤ 9*(z.G+z.v) := by
    by_contra! h
    linarith only [cost,m,v,x,mul_le_mul_of_nonneg_right h.le x]
  have w := mul_nonneg (sub_nonneg.mpr u.le) (sub_nonneg.mpr k)
  unfold base target U at cost
  linarith only [cost,w,r.1,v,u]

end Stats

namespace Compact
open Local.Batch.Quotient

def Regional (s : Finset ℕ) := ∀ (p : ArcId → ℝ), Flow p →
  (∀ i ∈ s, (observe (col p)).offer i < (observe (col p)).target) →
  (observe (col p)).Region → (observe (col p)).target ≤ score (col p)

def Extra := ∀ L : Limit, L.stats.mix ≤ L.Q

theorem without32 {s : Finset ℕ} (strip : 2 ∈ s) (built : Layouts s) (extra : Extra)
    (regional : Regional s) (comparison : Comparison (insert 32 s)) : ThreeQuarters := by
  apply after_upper
  apply finish
  intro L
  obtain ⟨flow,eq,bound⟩ := realization L
  have c := comparison _ flow
  have d := regional _ flow
  rw [eq] at c d
  have miss : ∀ i ∈ s, L.stats.offer i < L.stats.target :=
    fun i hi => L.gap (built L i hi)
  refine (not_lt_of_ge ?_) L.shortfall
  apply le_trans _ bound
  rcases lt_or_ge (L.stats.offer 32) L.stats.target with h|h
  · apply c
    intro i e
    rcases mem_insert.mp e with rfl|e
    · exact h
    exact miss _ e
  apply d miss
  apply L.stats.region (L.rate_bounds positive) (L.rate_bounds start)
    (L.rate_bounds missed).1 (L.rate_bounds matched).1 (miss _ strip) h
    ((extra L).trans_lt L.shortfall)
  rw [Stats.base]
  have u : 7+2*L.stats.G ≤ 2*L.Q + 18*L.stats.x*(L.stats.G+L.stats.v) := L.transverse
  linarith only [u,L.shortfall]

end Compact
end
end HP3D.Profile
