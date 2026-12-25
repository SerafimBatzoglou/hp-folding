module

public import FccHP.RuleCostPlan

/-! Index the one-hot accumulator cells and the designated bit wires in the same disjoint sums as the actual network. -/
@[expose] public section
namespace FccHP.RuleCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Verifier Protect
open Column (Family Read reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src : S → Data} {r : X → Data} {t n : S → ℕ} {C : ∀ s, Circuit (t s) (n s)}

theorem block (p : Value src t) :
    Value src (fun s => prime (t s) * ((t s+1)*prime (t s))) :=
  (Unary.prime p).mul ((p.add (constant src 1)).mul (Unary.prime p))

theorem wires (p : Value src t) (q : Value src n) :
    Value src (fun s => (vertices (t s) (n s)).size) :=
  (p.add q).add ((block p).add (Unary.length p))

theorem bit (p : Value src t) (q : Value src n) (i : ∀ s, Fin (Protect.length (t s)))
    (v : Value src (fun s => (i s).val)) :
    Value src (fun s => ((vertices (t s) (n s)).id (Verifier.bit (i s))).val) :=
  (p.add q).add ((block p).add v)

theorem cell (p : Value src t) (q : Value src n)
    (x : ∀ s, Fin (prime (t s))) (j : ∀ s, Fin (t s + 1))
    (z : ∀ s, ZMod (prime (t s)))
    (a : Value src (fun s => (x s).val)) (b : Value src (fun s => (j s).val))
    (c : Value src (fun s => (z s).val)) :
    Value src (fun s => ((vertices (t s) (n s)).id (Verifier.cell (x s,j s,z s))).val) := by
  have u := Unary.prime p
  have w := c.congr (j := fun s => ((order (prime (t s))).symm (z s)).val)
    (fun s => (Unary.residue _ (z s)).symm)
  exact (p.add q).add ((w.add (u.mul b)).add (((p.add (constant _ 1)).mul u).mul a))

theorem value (_p : Value src t)
    (z : ∀ s, ZMod (prime (t s)))
    (v : Program.Index src (fun s => residue (prime (t s))) z) :
    Value src (fun s => (z s).val) := by
  unfold Program.Index at v
  exact v.congr fun s => Unary.residue _ (z s)

end FccHP.RuleCost
