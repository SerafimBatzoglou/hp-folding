module

public import FccHP.CorrectCostStep

/-! Polynomial row updates include the right-hand side and account for a missing pivot. -/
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

theorem Line.weight (p : Line src idx A) (q : Line src idx B) (a : Value src n) (h : Value src t) :
    Elem src (fun s => multiplier (idx s) (A s) (B s)) := by
  let f := fun s (i : Fin (n s)) =>
    if Linear.pivot (idx s) (A s) = some (idx s i) then
      (B s).coeff (idx s i) / (A s).coeff (idx s i) else 0
  have u : Arr src f := by
    constructor
    intro X r g b i v
    have z := (p.pull g b).pivot (reindex a g b) i v
    exact choose z ((q.data.get g b i v).div (p.data.get g b i v) (reindex h g b))
      (zero _ _)
  exact u.sum a h

theorem Line.lowerCost (p : Line src idx A) (q : Line src idx B) (a : Value src n) (h : Value src t) :
    Line src idx (fun s => lower (idx s) (A s) (B s)) := by
  have w := p.weight q a h
  refine ⟨q.rhs.sub (w.mul p.rhs h) h,⟨?_⟩⟩
  intro X r g b i v
  have l := reindex h g b
  exact (q.data.get g b i v).sub ((w.pull g b).mul (p.data.get g b i v) l) l
end FccHP.CorrectCost
