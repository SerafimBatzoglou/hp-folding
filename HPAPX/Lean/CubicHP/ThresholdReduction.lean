module

public import CubicHP.ThresholdCount

/-! Quantitative transfer for a supplied threshold graph construction.
    The source hypotheses are explicit and required only for satisfiable tests. -/
@[expose] public section
namespace CubicHP.Threshold

open Code
variable {W : Type} {J r q Δ u v A : ℕ} {s : Fin J → ℕ}
  (D : Instance W) (G : ∀ i, Graph (s i))
  (recover : ∀ i, Finset (EdgeTriple (s i)) → W)

structure Source (q Δ u v : ℕ) : Prop where
  pos : ∀ i, 0 < s i
  degree : ∀ i, (G i).degreeBound Δ
  perfect : ∀ i, (∃ x, D.test u v i.val x = true) → Perfect (G i)
  witness : ∀ i, (∃ x, D.test u v i.val x = true) →
    ∀ p, (G i).Packing p → q*(s i-p.card) < s i → D.test u v i.val (recover i p) = true

variable (γ : Family r)
def candidates (big : 4096 ≤ r) (f : Fold (word G γ)) :=
  (List.finRange J).flatMap fun i =>
    List.ofFn fun c => recover i (read G γ big f i c)

def answer (big : 4096 ≤ r) (f : Fold (word G γ)) :=
  D.select (candidates G recover γ big f)

theorem candidate_mem (big : 4096 ≤ r) (f : Fold (word G γ)) (i : Fin J)
    (c : Fin (count r s i)) :
    recover i (read G γ big f i c) ∈ candidates G recover γ big f :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_ofFn.mpr ⟨c,rfl⟩⟩

theorem transfer (h : Ready q Δ J r) (expand : ImageBound γ)
    (pv : 0 < v) (vu : v < u) (seed : D.ratio A 1 D.seed) (many : tests A v ≤ J)
    (src : Source D G recover q Δ u v) (f : Fold (word G γ))
    {a : ℕ} (allow : a ≤ 2) (near : Approx f a (2^r)) :
    D.ratio u v (answer D G recover γ h.big f) := by
  have pos : 0 < J := by unfold tests at many; omega
  obtain ⟨k,feasible,good⟩ := Instance.last_exists pv vu.le seed pos (enough pv vu many)
  obtain ⟨c,pack,loss⟩ := at_threshold G γ h expand src.pos src.degree f allow near k
    (fun i hi => src.perfect i (feasible i hi))
  have pass := src.witness k (feasible k le_rfl) _ pack loss
  exact good _ (D.selects seed.1 (candidate_mem G recover γ h.big f k c) pass)

end CubicHP.Threshold
