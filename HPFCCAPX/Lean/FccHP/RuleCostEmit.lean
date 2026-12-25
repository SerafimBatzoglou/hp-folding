module

public import FccHP.RuleCostTransition

/-! Each output rule reads the final live cell and the designated bit. Its implication uses the computed Hadamard bit. -/
@[expose] public section
namespace FccHP.RuleCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Verifier Protect
open Column (Family Read reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src : S → Data} {r : X → Data} {t n : S → ℕ} {C : ∀ s, Circuit (t s) (n s)}

theorem emit (p : Value src t) (q : Value src n)
    (y : ∀ s, End (t s))
    (v : Program.Index src (fun s => ends (t s)) y) (u : Request) :
    Value src (fun s => view (Verifier.emit (Verifier.cell (n := n s) (t := t s))
      Verifier.bit (y s)) u) := by
  let j := fun s => (y s).1
  let z := fun s => (y s).2
  have a := Program.unpair (fun s => Number.fin (Protect.length (t s)))
    (fun s => residue (prime (t s))) y (Unary.prime p) v
  have h : Value src (fun s => (j s).val) := a.1
  have w := value p z a.2
  cases u with
  | inl k =>
    have b := bit p q j h
    fin_cases k
    · exact cell p q (fun s => sampleAt (t s) (j s)) (fun s => Fin.last (t s))
        z (Unary.sample p j h) p w
    · exact b
    · exact b
    exact b
  | inr r =>
    exact mapped (fun s => encodeAt (t s) (j s) (z s))
      (Unary.encodeAt p j h z w) (fun b => decide (r 0 = true → r 1 = b))

end FccHP.RuleCost
