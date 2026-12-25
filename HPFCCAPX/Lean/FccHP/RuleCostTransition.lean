module

public import FccHP.RuleCostStart

/-! The predecessor for a one witness bit is shifted by a field power. The other predecessor stays at the current residue. -/
@[expose] public section
namespace FccHP.RuleCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Verifier Protect
open Column (Family Read reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src : S → Data} {r : X → Data} {t n : S → ℕ} {C : ∀ s, Circuit (t s) (n s)}

theorem transition (p : Value src t) (q : Value src n)
    (y : ∀ s, Step (t s) (prime (t s)))
    (v : Program.Index src (fun s => steps (t s)) y) (u : Request) :
    Value src (fun s => view (Verifier.advance (Verifier.input (n := n s) (t := t s))
      Verifier.cell (y s)) u) := by
  let x := fun s => (y s).1
  let j := fun s => (y s).2.1
  let z := fun s => (y s).2.2
  have l := Unary.prime p
  have a := Program.unpair (fun s => Number.fin (prime (t s)))
    (fun s => (Number.fin (t s)).prod (residue (prime (t s)))) y (p.mul l) v
  have b := Program.unpair (fun s => Number.fin (t s))
    (fun s => residue (prime (t s))) (fun s => (y s).2) l a.2
  have h : Value src (fun s => (j s).val) := b.1
  have w := value p z b.2
  have e := Unary.increment p x a.1 j h
  have d := Unary.sub p z (fun s => increment (x s) (j s)) w e
  cases u with
  | inl k =>
    fin_cases k
    · exact h
    · exact cell p q x (fun s => (j s).castSucc)
        (fun s => z s - increment (x s) (j s)) a.1 h d
    · exact cell p q x (fun s => (j s).castSucc) z a.1 h w
    exact cell p q x (fun s => (j s).succ) z a.1 (h.add (constant _ 1)) w
  | inr r =>
    exact constant src (decide (r 3 = if r 0 then r 1 else r 2)).toNat

end FccHP.RuleCost
