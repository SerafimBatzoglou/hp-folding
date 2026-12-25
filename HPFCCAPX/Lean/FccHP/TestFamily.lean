module

public import FccHP.TestBatch

/-! Recovery of one assignment per Boolean constraint system from a
single FCC word. No upper bound on occurrences is imposed. -/
@[expose] public section
namespace FccHP.Test
open Clause
variable {v m w : ℕ} {T : System v m w} {i : Fin m} {p : Pattern w} {a : Assignment v}

open Coding Graded Seven Tripartite
variable {J K r : ℕ} {bits tests : Fin J → ℕ} {A : ∀ i, System (bits i) (tests i) w}

def Guarantee (A : ∀ i, System (bits i) (tests i) w) (K r : ℕ) (big : Large r) :=
  let code := Tape.encode big (population r (sizesAt tests w) (namesAt tests w))
  let G := repeated r (Torus.graphs (schemes (expanded A)))
  let word := (G.family code).word big.bits_pos
  word.length ≤ coefficient J w r * ((∑ i, tests i)+1)^4 ∧
  ∀ f : Fold word,
    let result := G.decode code big.bits_pos f.coord
    ∀ (a b : ℕ), Approx f a b → 2^r*a ≤ 2*b →
      ∀ i, (∀ k ≤ i, Satisfiable (A k)) →
        K*(failures (A i) (assignments A r result i)).card < tests i

theorem project (big : Large r)
    (h : Split.Guarantee (formulas A) (Split.routers (formulas A)) (factor w*K) r big) :
    Guarantee A K r big := by
  obtain ⟨sz,dec⟩ := h
  refine ⟨sz.trans (word_bound _ _ _),?_⟩
  intro f result a b approx ratio i sat
  have ok (k : Fin J) (l : k ≤ i) : Clause.Satisfiable (formulas A k) := perfect (sat k l)
  exact relative (A i) _ (dec f a b approx ratio i ok)

def target (w K : ℕ) := Split.target Split.degree (factor w*K)

theorem system_family (A : ∀ i, System (bits i) (tests i) w) (hJ : 0 < J)
    (valid : ∀ i, 0 < tests i) (K u : ℕ) :
    Guarantee A K (parameter J (target w K) u) (parameter_ok J (target w K) u).1 :=
  project _ (Split.unrestricted_family (formulas A) hJ
    (fun i => Nat.mul_pos (factor_pos w) (valid i)) _ u)

end FccHP.Test
