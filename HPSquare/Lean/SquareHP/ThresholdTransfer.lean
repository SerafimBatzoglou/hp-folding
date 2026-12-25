module

public import SquareHP.WeightedGraph

/-! Recover source solutions by trying every copy. This adapts the
    threshold selection proof of CubicHP.ThresholdReduction to the
    graph readout of the square word. -/
@[expose] public section
namespace SquareHP.Bridge
open CubicHP.Threshold
variable {W : Type} {J r q u v A : ℕ} {s : Fin J → ℕ}
  (D : Instance W) (G : ∀ i, CubicHP.Graph (s i))
  (recover : ∀ i, Finset (CubicHP.EdgeTriple (s i)) → W) (pos : 0 < total r s)

def choices (f : Fold (batch G pos)) : List W :=
  (List.finRange J).flatMap fun i =>
    List.ofFn fun c => recover i (restricted G pos f i c)

def convert (f : Fold (batch G pos)) := D.select (choices G recover pos f)

theorem candidate (f : Fold (batch G pos)) (i : Fin J) (c : Fin (count r s i)) :
    recover i (restricted G pos f i c) ∈ choices G recover pos f :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_ofFn.mpr ⟨c,rfl⟩⟩

theorem valid (seed : D.feasible D.seed = true) (f : Fold (batch G pos)) :
    D.feasible (convert D G recover pos f) = true :=
  D.feasible_select seed _

theorem transfer (h : Ready q 36 J r) (pv : 0 < v) (vu : v < u)
    (seed : D.ratio A 1 D.seed) (many : tests A v ≤ J)
    (src : Source D G recover q 36 u v) (f : Fold (batch G pos))
    {a : ℕ} (allow : a ≤ 2) (near : Approx f a (2^r)) :
    D.ratio u v (convert D G recover pos f) := by
  have nonempty : 0 < J := by unfold tests at many; omega
  obtain ⟨k,feasible,best⟩ := Instance.last_exists pv vu.le seed nonempty (enough pv vu many)
  obtain ⟨c,pack,loss⟩ := good G pos h src.pos src.degree f allow near k
    (fun i hi => src.perfect i (feasible i hi))
  have pass := src.witness k (feasible k le_rfl) _ pack loss
  exact best _ (D.selects seed.1 (candidate G recover pos f k c) pass)

end SquareHP.Bridge
