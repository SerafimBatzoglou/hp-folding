module

public import FccHP.LimitAmplify

/-! A uniform raw amplifier for every protected verifier circuit. Its graph is the tester used by the one-word reduction. -/
@[expose] public section
namespace FccHP.Limit
open Port (endpoint Fast)
open Program
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

open Verifier Protect Iterate

def seed (C : Circuit t n) (h : 0 < t) : GraphTape.Seed :=
  ⟨Protect.length t,C.source,(C.exact_source h).pos,(C.exact_source h).enough⟩

theorem circuit (h : 0 < N) :
    ∃ f, Fast f ∧ ∀ (t n : ℕ) (C : Circuit t n), 0 < t →
      f (GraphTape.encode C.source) = GraphTape.encode (Materialize.amplify C.source N) := by
  obtain ⟨f,p,e⟩ := total h
  refine ⟨f,p,?_⟩
  intro t n C pos
  rw [Materialize.amplify_eq]
  exact e (seed C pos)

theorem tester (big : Compare.target 16 ≤ N) :
    ∃ f, Fast f ∧ ∀ (t n : ℕ) (C : Circuit t n), 0 < t →
      f (GraphTape.encode C.source) = GraphTape.encode (C.tests N) ∧
      Tester (C.tests N).checks (C.tests N).inputs C.accept N := by
  obtain ⟨f,p,e⟩ := circuit ((Compare.target_positive _).trans_le big)
  refine ⟨f,p,?_⟩
  intro t n C pos
  exact ⟨by rw [e t n C pos,Materialize.amplify_eq]; rfl,C.tester pos big⟩

end FccHP.Limit
