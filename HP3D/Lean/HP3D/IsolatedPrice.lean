module

public import HP3D.IsolatedSound

/-! Evaluate all nine isolated-pair events by the distinct-row product theorem. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Isolated
open Run Terminal Trade

def rate (c : Code) (r : Rates) (i : Bool) :=
  if c.2.2 = 1 then tripleCost (source c) (host c) reserved r i
  else if c.2.2 = 2 then tripleCost (source c) (host c) watch r i
  else pairCost (source c) (host c) r i

def totalRate (r : Rates) (i : Bool) := ∑ c ∈ codes, rate c r i
def price (r : Rates) (i : Bool) := Trade.price r i + 5*totalRate r i

variable (L : Limit)

theorem one_rate (c : Code) : prob L (branch c) = Sample.neutral (rate c L.rate) := by
  by_cases d : c.2.2 = 1
  · have p : rate c L.rate = tripleCost (source c) (host c) reserved L.rate := by
      funext i; simp [rate,d]
    rw [p,← triple_prob L 0 (-1)]
    apply prob_iff
    filter_upwards [after_below,slant.combine below] with z a b
    simp only [branch,check,d,low,Trade.prev,a,b]
    simp [triple,below,same,M,Move.join,slant]
  by_cases e : c.2.2 = 2
  · have p : rate c L.rate = tripleCost (source c) (host c) watch L.rate := by
      funext i; simp [rate,e]
    rw [p,← vertical_three]
    apply prob_iff
    filter_upwards with z
    simp [branch,meet,check,e,low]
  have p : rate c L.rate = pairCost (source c) (host c) L.rate := by
    funext i; simp [rate,d,e]
  rw [p,← pair_prob L 0]
  apply prob_iff
  filter_upwards with z
  simp [branch,meet,check,d,e,low,same,below]

theorem rate_le : Sample.neutral (totalRate L.rate) ≤ prob L pattern := by
  rw [show Sample.neutral (totalRate L.rate) = _ from
    product_sum codes (fun c => rate c L.rate)]
  simpa only [one_rate] using all_codes L

theorem isolated : 7/2 + L.rate positive + Sample.neutral (price L.rate)/2 ≤ L.Q := by
  have b := combining L
  have q := rate_le L
  unfold Sample.neutral price at *
  linarith only [b,q]

end Isolated
end Scene
end
end HP3D.Profile
