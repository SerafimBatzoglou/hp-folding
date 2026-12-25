module

public import FccHP.HeightCostBounds

/-! Compute the parameters at a requested level, with a trace capped by the dimensions at the chosen height. -/
@[expose] public section
namespace FccHP.HeightCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ}

theorem rateCost (big : Large r) (p : Value src n) (q : Value src k)
    (v : ∀ s, k s ≤ height big (n s)) :
    Value src (fun s => rate r (k s)) := by
  refine Unary.iterate q ((constant _ (r^8)).add (p.mul p)) (fun _ => rate r)
    (constant _ r) (fun s _ e => rate_bound big (e.trans (v s))) ?_
  intro X z g u i a b
  exact (b.mul b).congr fun _ => by rw [rate,pow_two]

theorem depthCost (big : Large r) (p : Value src n) (q : Value src k)
    (v : ∀ s, k s ≤ height big (n s)) :
    Value src (fun s => Tower.depth r (k s)) :=
  (Unary.log (rateCost big p q v)).congr fun s => by
    rw [Tower.rate_eq big,Nat.clog_pow _ _ (by decide)]

theorem widthCost (big : Large r) (p : Value src n) (q : Value src k)
    (v : ∀ s, k s ≤ height big (n s)) :
    Value src (fun s => Coding.width r (k s)) := by
  have a := rateCost big p q v
  have b := a.mul a
  exact (b.mul b).congr fun _ => by rw [Coding.width,show 4 = 2*2 by decide,pow_mul,pow_two,pow_two]

theorem arityCost (big : Large r) (p : Value src n) (q : Value src k)
    (v : ∀ s, k s < height big (n s)) :
    Value src (fun s => arity r (k s)) :=
  Unary.pow ((constant _ 2).mul (rateCost big p q (fun s => (v s).le)))
    ((constant _ (2^(2*r))).add p) (fun s => arity_bound big (v s))

end FccHP.HeightCost
