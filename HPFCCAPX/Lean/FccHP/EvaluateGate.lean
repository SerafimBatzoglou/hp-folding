module

public import FccHP.EvaluatePrefix

/-! Compute the next gate by reading two earlier bits, and dispatch to the entry of its four-bit operation table. -/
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

theorem earlierBit (p : Output src (fun s => prefixBits (C s) (w s) (i s)))
    (j : ∀ s, Fin (n s)) (h : ∀ s, (j s).val = i s)
    (x : ∀ s, Wire (t s) (n s)) (e : ∀ s, earlier (j s) (x s))
    (q : Value src (fun s => Layout.rank (x s))) :
    Code src Number.bool (fun s => (C s).state (w s) (x s)) := by
  refine RuleCost.bool _ ((atBit p q).congr ?_)
  intro s
  apply wire
  intro k eq
  have b := e s
  rw [eq] at b
  rw [← h]
  exact b

theorem step (p : RuleCost.Plan src C) (g : X → S) {r : X → Data}
    (u : Output r (fun y => src (g y))) (j : ∀ y, Fin (n (g y)))
    (v : Value r (fun y => (j y).val))
    (h : Output r (fun y => prefixBits (C (g y)) (w (g y)) (j y).val)) :
    Output r (fun y => prefixBits (C (g y)) (w (g y)) ((j y).val+1)) := by
  have a := earlierBit h j (fun _ => rfl) (fun y => (C (g y)).left (j y))
    (fun y => (C (g y)).left_lt _) (p.left.atRow g u j v)
  have b := earlierBit h j (fun _ => rfl) (fun y => (C (g y)).right (j y))
    (fun y => (C (g y)).right_lt _) (p.right.atRow g u j v)
  let f := fun x z y => ((C (g y)).op (j y) x z).toNat
  have z := a.lookup (fun x y => f x ((C (g y)).state (w (g y)) ((C (g y)).right (j y))) y)
    (fun x => b.lookup (f x) (fun d => (p.op x d).atRow g u j v))
  exact (h.append (Issue.singleton z)).congr (fun y => (append _ _ _).symm)

end FccHP.Evaluate
