module

public import FccHP.RuleCostGates

/-! Assemble the entire indexed network and discharge every rule-generation obligation in the amplifier. -/
@[expose] public section
namespace FccHP.RuleCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Verifier Protect
open Column (Family Read reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src : S → Data} {r : X → Data} {t n : S → ℕ} {C : ∀ s, Circuit (t s) (n s)}

theorem Plan.row (p : Plan src C) (u : Request) :
    Family src (fun s => indices (t s) (n s))
      (fun s i => view (Verifier.rule (C s) i) u) := by
  let a := fun s => starts (t s)
  let b := fun s => steps (t s)
  let c := fun s => ends (t s)
  have m := Unary.prime p.inputs
  apply Column.sum (e := fun s => RuleCost.gates (n s))
    (w := fun s => (a s).sum ((b s).sum (c s))) (p.gates.add (constant src 1)) _ (p.gate u)
  apply Column.sum (e := a) (w := fun s => (b s).sum (c s)) (m.mul m)
  · apply Column.family
    intro X r g v i h
    exact initial (reindex p.inputs g v) (reindex p.gates g v) i h u
  apply Column.sum (e := b) (w := c) (m.mul (p.inputs.mul m))
  · apply Column.family
    intro X r g v i h
    exact transition (reindex p.inputs g v) (reindex p.gates g v) i h u
  apply Column.family
  intro X r g v i h
  exact emit (reindex p.inputs g v) (reindex p.gates g v) i h u

theorem Plan.network (p : Plan src C) : Column.Rules src (fun s => Verifier.network (C s)) := by
  refine ⟨Unary.length p.inputs,wires p.inputs p.gates,counts p.inputs p.gates,?_,
    fun k => p.row (.inl k),fun a => p.row (.inr a)⟩
  obtain ⟨u,e⟩ := Batch.setup src (fun s => Protect.length (t s))
  let g := fun x : Batch.Items (fun s => Protect.length (t s)) => x.1
  exact bit (reindex p.inputs g u) (reindex p.gates g u) (fun x => x.2) e

theorem Plan.amplify (p : Plan src C) {L : ℕ} (h : 0 < L) :
    Output src (fun s => GraphTape.encode ((C s).tests L)) :=
  Column.circuit C p.network h

end FccHP.RuleCost
