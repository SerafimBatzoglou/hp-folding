module

public import FccHP.AccessCost

/-! Single-tape indexed reads. The first component carries the query index as its length and the second carries the graph. -/
@[expose] public section
namespace FccHP.Access
open GraphTape Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data Field unary rows finite)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ}

def answer (f : Data → ℕ → ℕ) (x : Data × Data) := Format.unaries (f x.2 x.1.length)

def Reader (f : Data → ℕ → ℕ) :=
  Nonempty (TM0ComputableInPolyTime Machine.pair id (answer f))

theorem scalar {f : Data → ℕ → ℕ}
    (p : Num home k (fun s => f (home.a s) (home.u s).length)) (h : k < 50) :
    Reader f :=
  Series.machine (F := answer f) (Series.unary p h) (by omega) (by decide)

theorem readers :
    Reader lhs ∧ Reader rhs ∧ Reader input ∧
    (∀ j, Reader (fun a i => test a i j)) ∧ (∀ j, Reader (fun a i => observe a i j)) := by
  have z := (lengths home).1
  exact ⟨scalar (leftCost z) (by decide),scalar (rightCost z) (by decide),
    scalar (inputCost z) (by decide),fun j => scalar (testCost z (const home j)) (by decide),
    fun j => scalar (readingCost z (const home j)) (by decide)⟩
end FccHP.Access
