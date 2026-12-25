module

public import SquareHP.GraphEstimate
public import CubicHP.ThresholdReduction

/-! Every graph of the batch uses its own copies. A single
    square word represents the entire weighted disjoint union. -/
@[expose] public section
namespace SquareHP.Bridge
open CubicHP.Threshold
variable {J q r : ℕ} {s : Fin J → ℕ}
  (G : ∀ i, CubicHP.Graph (s i)) (pos : 0 < total r s)

def batch (G : ∀ i, CubicHP.Graph (s i)) (pos : 0 < total r s) :=
  target (combine r G).union pos

def restricted (G : ∀ i, CubicHP.Graph (s i)) (pos : 0 < total r s)
    (f : Fold (batch G pos)) (i : Fin J) (c : Fin (count r s i)) :=
  unpack r G (read (combine r G).union pos f) i c

theorem good (h : Ready q 36 J r) (sz : ∀ i, 0 < s i) (deg : ∀ i, (G i).degreeBound 36)
    (f : Fold (batch G pos)) {a : ℕ} (allow : a ≤ 2) (near : Approx f a (2^r))
    (k : Fin J) (feasible : ∀ i ≤ k, Perfect (G i)) :
    ∃ c, (G k).Packing (restricted G pos f k c) ∧
      q*(s k - (restricted G pos f k c).card) < s k := by
  obtain ⟨large,nonzero,bound,small⟩ := weights h.big sz k
  obtain ⟨p,pack,missing⟩ := comparison r G k feasible
  have tail : r^100 * (total r s - p.card) ≤ 4 * weight r s k := by rwa [missing]
  obtain ⟨ok,loss⟩ := extract (combine r G).union pos h large (copy_degree r G deg)
    nonzero bound pack tail f allow near
  exact good_copy G k ok loss

end SquareHP.Bridge
