module

public import CubicHP.OccurrenceOrbit

/-! Pointwise approximation transfer with the graph and matching
    stages discharged. The hypothesis concerns only the supplied formulas. -/
@[expose] public section
namespace CubicHP.Clause

open Threshold
variable {J : ℕ} {l m : Fin J → ℕ} {W : Type}
  (F : ∀ i, Formula (l i) (m i)) (recover : ∀ i, Assignment (m i) → W)

def graphs (i : Fin J) := Patch.graph (covered (cycle (F i)))
def extract := Patch.decode (fun i => system (cycle (F i))) (decode F recover)

theorem formula_source (D : Instance W) {q B u v : ℕ} (h : FormulaSource D F recover q B u v) :
    Source D (graphs F) (extract F recover) (4032*q*B) 36 u v := by
  rw [show 4032*q*B = 672*(6*q*B) by
    simp only [show 4032 = 672*6 by rfl,Nat.mul_assoc]]
  exact graph_source D F recover (fun i => cycle (F i)) h

theorem guarantee (q B A u v : ℕ) (pv : 0 < v) (vu : v < u) :
    let J := tests A v
    let Q := 4032*q*B
    let r := parameter Q 36 J
    ∃ γ : Code.Family r, ∀ (W : Type) (D : Instance W) (l m : Fin J → ℕ)
        (F : ∀ i, Formula (l i) (m i)) (recover : ∀ i, Assignment (m i) → W),
      D.ratio A 1 D.seed → FormulaSource D F recover q B u v →
        (∀ f : Fold (word (graphs F) γ),
          D.feasible (answer D (graphs F) (extract F recover) γ (ready Q 36 J).big f) = true) ∧
        (∀ f : Fold (word (graphs F) γ), Approx f 1 (2^r) →
          D.ratio u v (answer D (graphs F) (extract F recover) γ (ready Q 36 J).big f)) := by
  intro J Q r
  obtain ⟨γ,ok⟩ := Threshold.guarantee Q 36 A u v pv vu
  exact ⟨γ,fun W D l m F recover seed h =>
    ok W D _ (graphs F) (extract F recover) seed (formula_source F recover D h)⟩

end CubicHP.Clause
