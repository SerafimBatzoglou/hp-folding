module

public import CubicHP.TestSource

/-! Conditional solution transfer from bounded-arity tests through
    the entire word construction, with explicit inputs and fixed constants. -/
@[expose] public section
namespace CubicHP.Constraint
open Clause

open Threshold
variable {J k : ℕ} {W : Type} {l m e : Fin J → ℕ}
  (T : ∀ i, Tests (l i) (m i) k)
  (recover : ∀ i, Assignment (m i) → W)
  (E : ∀ i, Edges (formulas T i) (e i))

def compiled := graphs (splitFamily (formulas T) E)
def answers := extract (splitFamily (formulas T) E)
    (unsplit (formulas T) (decode (k := k) (l := l) recover))

def denominator (q k D H : ℕ) :=
  4032*((1+6*D)*(factor k*q)*(1+H))*(1+6*D)

theorem guarantee (q k D H A u v : ℕ) (pv : 0 < v) (vu : v < u) :
    let J := tests A v
    let Q := denominator q k D H
    let r := parameter Q 36 J
    ∃ γ : Code.Family r, ∀ (W : Type) (I : Instance W) (l m e : Fin J → ℕ)
        (T : ∀ i, Tests (l i) (m i) k) (recover : ∀ i, Assignment (m i) → W)
        (E : ∀ i, Edges (formulas T i) (e i)),
      I.ratio A 1 I.seed → TestSource I T recover q u v → (∀ i, (E i).Local D H) →
        (∀ f : Fold (word (compiled T E) γ),
          I.feasible (answer I (compiled T E) (answers T recover E) γ (ready Q 36 J).big f) = true) ∧
        (∀ f : Fold (word (compiled T E) γ), Approx f 1 (2^r) →
          I.ratio u v (answer I (compiled T E) (answers T recover E) γ (ready Q 36 J).big f)) := by
  intro J Q r
  obtain ⟨γ,ok⟩ := three_guarantee (factor k*q) D H A u v pv vu
  refine ⟨γ,?_⟩
  intro W I l m e T recover E seed src localE
  exact ok W I _ _ _ _ _ E seed (to_three I T recover src) localE

end CubicHP.Constraint
