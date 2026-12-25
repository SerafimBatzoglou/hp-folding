module

public import FccHP.EvaluateGate

/-! Evaluate any topologically ordered circuit on a computed witness. The whole array has exactly t+n bits. -/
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

theorem state (p : RuleCost.Plan src C) (u : Output src (fun s => List.ofFn (w s))) :
    Output src (fun s => prefixBits (C s) (w s) (n s)) := by
  refine Stages.run p.gates (p.inputs.add p.gates) (fun s => prefixBits (C s) (w s))
    (u.congr (fun _ => by simp [prefixBits])) ?_ (fun g h j v r => step (w := w) p g h j v r)
  intro s k hk
  simp [prefixBits,hk]

theorem totalBit (p : RuleCost.Plan src C) (u : Output src (fun s => List.ofFn (w s)))
    (x : ∀ s, Wire (t s) (n s)) (v : Value src (fun s => Layout.rank (x s))) :
    Value src (fun s => ((C s).state (w s) (x s)).toNat) :=
  (atBit (state (w := w) p u) v).congr fun _ => wire _ _ _ _ (fun i _ => i.isLt)

theorem accepts (p : RuleCost.Plan src C) (u : Output src (fun s => List.ofFn (w s))) :
    Value src (fun s => ((C s).accept (w s)).toNat) :=
  totalBit (w := w) p u (fun s => (C s).out) p.out

end FccHP.Evaluate
