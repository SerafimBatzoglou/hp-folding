module

public import FccHP.RecoverCostCompare

/-! Read the same objective circuit on any computed witness, including a rejected one. Compare in the optimization mode specified by the instance. -/
@[expose] public section
namespace FccHP.RecoverCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex)
variable {S X : Type} {src a b : S → Data} {i j k n : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Protect Threshold
variable {p : S → Input} {x y : ∀ s, Bits (p s).t}

theorem digits (h : GateTape.Objective src p) (a : Output src (fun s => List.ofFn (x s))) :
    Column.Read src (fun s => (p s).m)
      (fun s i => ((p s).obj.bundle.digits (x s) i.val).toNat) := by
  have u := Evaluate.state (w := x) h.circuit a
  obtain ⟨g,_⟩ := Batch.setup src (fun s => (p s).m)
  have r := GateTape.atBit (GateTape.post u (fun y : Batch.Items (fun s => (p s).m) => y.1) g)
    (i := fun y : Batch.Items (fun s => (p s).m) => Layout.rank ((p y.1).obj.bits y.2)) h.digits
  refine r.congr ?_
  intro y
  simp only [Valuation.Bundle.digits,Valuation.Objective.bundle,Function.comp_apply,
    dite_eq_left y.2.isLt]
  exact Evaluate.wire _ _ _ _ (fun i _ => i.isLt)

theorem wins (h : GateTape.Objective src p) (a : Output src (fun s => List.ofFn (x s)))
    (b : Output src (fun s => List.ofFn (y s))) :
    Value src (fun s => flag ((p s).mode.dominates
      ((p s).obj.value (x s)) ((p s).obj.value (y s)))) := by
  let f := fun d : Mode => fun s => flag (d.dominates
    ((p s).obj.value (x s)) ((p s).obj.value (y s)))
  have da := digits (x := x) h a
  have db := digits (x := y) h b
  refine CompareCost.dispatch h.mode f ?_
  intro d
  cases d
  · exact compare h.width db da
  exact compare h.width da db
end FccHP.RecoverCost
