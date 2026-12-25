module

public import FccHP.WalkReports

/-! Access the test bit under a symbol pair and the designated bit under a symbol, returning the same numbers as the finite binary alphabet. -/
@[expose] public section
namespace FccHP.Motion
open Program Mix Normalize Power
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S : Type} {src : S → Data} {N : S → ℕ} {B : ∀ s, System (N s)}
variable {z : ∀ s, Copy (B s).tests (N s)} {d : S → Fin degree} {t n : ℕ}

theorem bit (b : Table.Bit) :
    (Iterate.flag b).toNat = (Number.bit.id b).val := by
  change (finTwoEquiv (Number.bit.id b)).toNat = (Number.bit.id b).val
  generalize Number.bit.id b = j
  fin_cases j <;> rfl

theorem test (p : Graph src B) {i : S → ℕ} (v : Value src i)
    (a : Table.Symbol × Table.Symbol) :
    Value src (fun s => Access.test (GraphTape.encode (B s)) (i s)
      (Materialize.pairs.id a).val) := by
  have z := Access.testCost (Port.field home 0) (const home (Materialize.pairs.id a).val)
  have h := Series.machine (F := fun x => Format.unaries
    (Access.test x.2 (Access.get x.1 0) (Materialize.pairs.id a).val))
    (Series.unary z (by decide)) (by decide) (by decide)
  exact (v.word.pair p.raw h).congr fun s => by simp only [single]

theorem read (p : Graph src B) {i : ∀ s, Fin (N s)} (v : Value src (fun s => (i s).val))
    (a : Table.Symbol) :
    Code src Number.bit (fun s => (B s).src.read (i s) a) := by
  have z := Access.readingCost (Port.field home 0) (const home (Number.symbol.id a).val)
  have h := Series.machine (F := fun x => Format.unaries
    (Access.observe x.2 (Access.get x.1 0) (Number.symbol.id a).val))
    (Series.unary z (by decide)) (by decide) (by decide)
  exact (v.word.pair p.raw h).congr fun s => by simp only [single,Access.reading,bit]

end FccHP.Motion
