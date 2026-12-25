module

public import FccHP.RuleCostAddress

/-! Each initial row reads its own time-zero cell and accepts exactly the initialization to the one-hot code of zero. -/
@[expose] public section
namespace FccHP.RuleCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Verifier Protect
open Column (Family Read reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src : S → Data} {r : X → Data} {t n : S → ℕ} {C : ∀ s, Circuit (t s) (n s)}

theorem initial (p : Value src t) (q : Value src n)
    (y : ∀ s, Start (prime (t s)))
    (v : Program.Index src (fun s => starts (t s)) y) (u : Request) :
    Value src (fun s => view (Verifier.initial (Verifier.cell (n := n s) (t := t s)) (y s)) u) := by
  have h := Program.unpair (fun s => Number.fin (prime (t s)))
    (fun s => residue (prime (t s))) y (Unary.prime p) v
  have z := value p (fun s => (y s).2) h.2
  cases u with
  | inl k =>
    exact cell p q (fun s => (y s).1) (fun _ => 0) (fun s => (y s).2)
      h.1 (constant src 0) z
  | inr a =>
    let b := fun s => decide ((0 : ZMod (prime (t s))) = (y s).2)
    have r : Value src (fun s => (b s).toNat) := by
      refine (z.eq (constant src 0)).congr ?_
      intro s
      simp only [b,flag,ZMod.val_eq_zero,eq_comm (a := (0 : ZMod (prime (t s))))]
      by_cases e : (y s).2 = 0 <;> simp [e]
    exact mapped b r (fun j => decide (a 0 = j))

end FccHP.RuleCost
