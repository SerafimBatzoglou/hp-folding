module

public import FccHP.RuleCostEmit

/-! Read both input wires and the truth table of each circuit gate. The extra assertion on the output uses the designated wire four times. -/
@[expose] public section
namespace FccHP.RuleCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Verifier Protect
open Column (Family Read reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src : S → Data} {r : X → Data} {t n : S → ℕ} {C : ∀ s, Circuit (t s) (n s)}

theorem rank {m l : ℕ} (x : Wire m l) :
    Layout.rank x = ((vertices m l).id (Verifier.gate x)).val := by cases x <;> rfl

theorem Plan.gate (p : Plan src C) (u : Request) :
    Family src (fun s => RuleCost.gates (n s))
      (fun s i => view (Verifier.rule (C s) (.inl i)) u) := by
  apply Column.sum (e := fun s => Number.fin (n s)) (w := fun _ => Number.fin 1) p.gates
  · apply Column.family
    intro X r g v j h
    have w : Value r (fun x => (j x).val) := h
    cases u with
    | inl k =>
      have a := (reindex p.inputs g v).add w
      fin_cases k
      · exact a
      · exact (p.left.atRow g v j w).congr fun _ => rank _
      · exact (p.right.atRow g v j w).congr fun _ => rank _
      exact a
    | inr a =>
      exact mapped (fun x => (C (g x)).op (j x) (a 1) (a 2))
        ((p.op (a 1) (a 2)).atRow g v j w) (fun b => decide (a 0 = b))
  apply Column.family
  intro X r g v j h
  cases u with
  | inl k => exact (reindex p.out g v).congr fun _ => rank _
  | inr a => exact constant r (a 0).toNat

theorem counts (p : Value src t) (q : Value src n) :
    Value src (fun s => (indices (t s) (n s)).size) := by
  have w := Unary.prime p
  exact (q.add (constant src 1)).add ((w.mul w).add
    ((w.mul (p.mul w)).add ((Unary.length p).mul w)))

end FccHP.RuleCost
