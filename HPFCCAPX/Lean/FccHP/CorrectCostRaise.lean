module

public import FccHP.CorrectCostLower

/-! Back substitution computes the complete dot product and updates exactly the pivot coordinate. -/
@[expose] public section
namespace FccHP.CorrectCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Protect ProbeCost
open Physical (Rows Holds holds every le)
variable {S X : Type} {src a b : S → Data} {i j k t n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Protect.Linear (Row)
variable {I : S → Type} {idx : ∀ s, Fin (n s) ≃ I s}
  {L : ∀ s, List (Row (F (t s)) (I s))} {A B : ∀ s, Row (F (t s)) (I s)}
  {x : ∀ s, I s → F (t s)}
variable [∀ s, DecidableEq (I s)]
variable [∀ s, Fintype (I s)]

omit [∀ s, DecidableEq (I s)] in
theorem Line.plug (p : Line src idx A) (q : Arr src (fun s j => x s (idx s j)))
    (a : Value src n) (h : Value src t) :
    Elem src (fun s => Linear.plug (A s) (x s)) := by
  have b : Arr src (fun s j => (A s).coeff (idx s j) * x s (idx s j)) :=
    ⟨fun g b j v => (p.data.get g b j v).mul (q.get g b j v) (reindex h g b)⟩
  exact (b.sum a h).congr fun s =>
    Equiv.sum_comp (idx s) (fun i => (A s).coeff i * x s i)

theorem Line.raiseCost (p : Line src idx A) (q : Arr src (fun s j => x s (idx s j)))
    (a : Value src n) (h : Value src t) :
    Arr src (fun s j => raise (idx s) (A s) (x s) (idx s j)) := by
  have y := p.rhs.sub (p.plug (x := x) q a h) h
  constructor
  intro X r g b j v
  have u := reindex h g b
  have z := (p.pull g b).pivot (reindex a g b) j v
  have k := (y.pull g b).div (p.data.get g b j v) u
  exact (q.get g b j v).add (choose z k (zero _ _)) u
end FccHP.CorrectCost
