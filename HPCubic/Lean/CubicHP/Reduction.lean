module

public import CubicHP.Encoding
public import CubicHP.Minority

/-! Exact integer comparison for Section 5 of SHIFT_DOUBLE.
The two geometric scores and the cost of the search are separate obligations. -/
@[expose] public section
namespace CubicHP.Ratio

abbrev Solver := (w : Word) → Fold w
def cutoff : ℕ := 25000000

/-- The price is in thirds. The three alternatives bound Y - 18 in the
three ranges of the balancing multiplier. Keep all coefficients exact. -/
def PriceBound (k price : ℕ) : Prop :=
  (10000 * 233) * price ≤ (10000 * 233) * 54 + 3 * 960 * 921 * k ∨
  (216 * 240000) * price ≤ (216 * 240000) * 54 + 3 * 48 * (19 * 921 * 24 - 10000) * k ∨
  60000 * price ≤ 60000 * 54 + 3 * (36 * 921 - 10000) * k

theorem price_cap {k price : ℕ} (h : PriceBound k price) :
    500 * price ≤ 500 * 54 + 579 * k := by
  rcases h with h | h | h <;> omega

/-- Outcomes sufficient for the two legal geometric candidates. F is
eliminated from the first alternative using the clipping loss of 232. -/
structure Comparison (k mixed circular : ℕ) : Prop where
  estimates :
    15921 * k ≤ 10000 * (circular + 232) ∨
    ∃ d v price : ℕ, 3 * k ≤ 3 * d + price + 10 * v + 2 ∧
      3 * (k + d) + v ≤ 2 * (mixed + 2424) ∧ PriceBound k price

theorem slope {k m c score : ℕ} (h : Comparison k m c) (hm : m ≤ score)
    (hc : c ≤ score) : 15921 * k ≤ 10000 * (score + 2427) := by
  rcases h.estimates with high | ⟨d,v,price,ledger,walk,prices⟩
  · omega
  · have := price_cap prices
    omega

theorem cutoff_ratio {k score : ℕ} (large : cutoff ≤ k)
    (gain : 15921 * k ≤ 10000 * (score + 2427)) :
    199 * (4 * k + 2) ≤ 500 * score := by
  unfold cutoff at large
  omega

/-- Any additional candidates are harmless if the algorithm still dominates
both proved ones by actual score. Only the large regime needs the comparison. -/
def Geometric (fast : Solver) : Prop :=
  ∀ w, cutoff ≤ minority w → ∃ mixed circular : Fold w,
    Comparison (minority w) mixed.score circular.score ∧
      mixed.score ≤ (fast w).score ∧ circular.score ≤ (fast w).score

def ExactSmall (pick : Solver) : Prop :=
  ∀ w, 0 < minority w → minority w < cutoff → optimum w ≤ (pick w).score

def certified (fast pick : Solver) (w : Word) : Fold w :=
  if minority w = 0 ∨ cutoff ≤ minority w ∨
      199 * (4 * minority w + 2) ≤ 500 * (fast w).score
  then fast w else pick w

theorem certified_score {fast pick : Solver} (geometry : Geometric fast)
    (small : ExactSmall pick) (w : Word) (other : Fold w) :
    199 * other.score ≤ 500 * (certified fast pick w).score := by
  have upper := other.minority_bound
  unfold certified
  split
  · rename_i h
    rcases h with zero | large | good
    · rw [other.zero_minority zero]
      omega
    · obtain ⟨m,c,table,hm,hc⟩ := geometry w large
      have := cutoff_ratio large (slope table hm hc)
      omega
    · omega
  · rename_i h
    have := small w (by omega) (by omega)
    have := other.le_optimum
    omega

/-- Conditional assembly. Removing all three hypotheses is required to
finish the theorem. -/
theorem reduction {fast pick : Solver} (geometry : Geometric fast)
    (small : ExactSmall pick) (time : Timed (certified fast pick)) : Target :=
  ⟨certified fast pick, time, certified_score geometry small⟩

end CubicHP.Ratio
