module

public import FccHP.RecoverCostAnswers

/-! Sum a computed column of unary lengths by concatenating their undelimited payloads. -/
@[expose] public section
namespace FccHP.ProbeCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Seven Alphabet
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {P : Source.Problem} {A : Source.Algorithm P}

theorem tally (w : Value src n) {f : ∀ s, Fin (n s) → ℕ} (p : Read src n f) :
    Value src (fun s => ∑ i, f s i) := by
  have v : Value (Batch.codes src n) (fun u => f u.1 u.2) := p
  let a := fun s i => (unaries (f s i)).take (f s i)
  refine (Batch.each w a (v.word.take v)).length.congr ?_
  intro s
  rw [Series.size]
  apply Finset.sum_congr rfl
  intro i _
  have e : ∀ k, (unaries k).length = k+1 := Format.length_nat
  simp [a,e]

theorem row (f : ∀ s, Fin (n s) → ℕ)
    (w : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun x => src (g x)) →
      ∀ j : ∀ x, Fin (n (g x)), Value r (fun x => (j x).val) →
      Value r (fun x => f (g x) (j x))) : Read src n f := by
  obtain ⟨u,v⟩ := Batch.setup src n
  exact w (fun x : Batch.Items n => x.1) u (fun x => x.2) v
end FccHP.ProbeCost
