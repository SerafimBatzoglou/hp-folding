module

public import FccHP.RecoverCostEvaluate

/-! Recheck candidate validity and retain the candidate on a tie, exactly as in the threshold plan. -/
@[expose] public section
namespace FccHP.RecoverCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex)
variable {S X : Type} {src a b : S → Data} {i j k n : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Protect Threshold

def problem (s : Format.Source) :=
  s.val.obj.problem s.val.mode s.val.baseline s.property.2

variable {z : S → Format.Source} {x y : ∀ s, Bits (z s).val.t}

theorem better (h : GateTape.Objective src (fun s => (z s).val))
    (a : Output src (fun s => List.ofFn (x s))) (b : Output src (fun s => List.ofFn (y s))) :
    Output src (fun s => List.ofFn ((problem (z s)).select (x s) (some (y s)))) := by
  have w := wins (x := y) (y := x) h b a
  have r := Evaluate.accepts (w := y) h.circuit b
  have m : Value src (fun s => flag ((problem (z s)).valid (y s) = true ∧
      (problem (z s)).mode.dominates ((problem (z s)).value (y s))
        ((problem (z s)).value (x s)))) := by
    refine (r.mul w).congr ?_
    intro s
    have e (d : Bool) (p : Prop) [Decidable p] :
        d.toNat * flag p = flag (d = true ∧ p) := by cases d <;> simp [flag]
    exact e _ _
  refine (choose m b a).congr ?_
  intro s
  rw [Problem.select]
  split <;> rfl

def data {n : ℕ} : Option (Bits n) → Data
  | none => [false]
  | some u => true :: List.ofFn u

theorem present {v : ∀ s, Option (Bits (n s))}
    (p : Output src (fun s => data (v s))) :
    Value src (fun s => flag ((v s).isSome = true)) := by
  refine (GateTape.atBit p (constant _ 0)).congr ?_
  intro s
  cases v s <;> rfl
end FccHP.RecoverCost
