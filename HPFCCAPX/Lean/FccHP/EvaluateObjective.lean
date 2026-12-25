module

public import FccHP.EvaluateState

/-! Expose the baseline objective in little-endian order. Only individual bits and their count use unary values. -/
@[expose] public section
namespace FccHP.Evaluate
open Port (endpoint Fast)
open Program NPComplete.CookLevin Verifier Protect
open GateTape (atBit)
open Format (Input)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k t n m : S → ℕ} {N T M : ℕ}
variable {C : ∀ s, Circuit (t s) (n s)} {w : ∀ s, Bits (t s)}

variable {p : S → Input}

def digits (x : Input) := x.obj.bundle.digits x.baseline

theorem digit (x : Input) (i : Fin x.m) :
    digits x i.val = x.obj.circuit.state x.baseline (x.obj.bits i) := by
  simp only [digits,Valuation.Bundle.digits,Valuation.Objective.bundle,
    Function.comp_apply,dite_eq_left i.isLt]

theorem bits (h : GateTape.Objective src p) :
    Column.Read src (fun s => (p s).m) (fun s i => (digits (p s) i.val).toNat) := by
  have u := state (w := fun s => (p s).baseline) h.circuit h.baseline
  obtain ⟨g,v⟩ := Batch.setup src (fun s => (p s).m)
  have r := atBit (GateTape.post u (fun x : Batch.Items (fun s => (p s).m) => x.1) g)
    (i := fun x : Batch.Items (fun s => (p s).m) => Layout.rank ((p x.1).obj.bits x.2)) h.digits
  refine r.congr ?_
  intro x
  dsimp only
  rw [digit]
  exact wire _ _ _ _ (fun i _ => i.isLt)

theorem number (h : GateTape.Objective src p) :
    Output src (fun s => List.ofFn (fun i : Fin (p s).m => digits (p s) i.val)) := by
  have a := Issue.singleton (b := fun x : Batch.Items (fun s => (p s).m) =>
    digits (p x.1) x.2.val) (bits h)
  exact (Batch.each h.width (fun s i => [digits (p s) i.val]) a).congr
    fun s => Issue.joinBits (fun i : Fin (p s).m => digits (p s) i.val)

end FccHP.Evaluate
