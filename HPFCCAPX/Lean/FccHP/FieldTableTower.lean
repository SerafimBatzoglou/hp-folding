module

public import FccHP.FieldTableRead

/-! Materialize each quadratic extension once. A bound on the top cardinality suffices for all intermediate states. -/
@[expose] public section
namespace FccHP.FieldTable
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Tower QuadraticAlgebra
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {L : ∀ s, Level (k s)}

theorem monotone : Monotone size := by
  intro a b h
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

theorem tower (p : Value src k) (q : Value src n) (h : ∀ s, size (k s) ≤ n s) :
    Output src (fun s => data (ground (k s))) := by
  have d : Value src (fun s => cap (n s)) :=
    ((q.add (constant _ 1)).add ((constant _ 3).mul q)).add
      ((constant _ 2).mul ((q.mul q).mul q))
  refine Stages.run p d (fun _ i => data (ground i))
    (WordPrint.literal _ _) (fun s i v => bound _ ((monotone v).trans (h s))) ?_
  intro X a g u j w b
  have c := read (L := fun x => ground (j x).val) b
  exact c.next.write

theorem groundCost (p : Value src k) (q : Value src n) (h : ∀ s, size (k s) ≤ n s) :
    Ops src (fun s => ground (k s)) :=
  read (tower p q h)

theorem stage {big : Large r} (p : Value src n) (q : Value src k)
    (h : ∀ s, k s < height big (n s)) :
    Ops src (fun s => fieldAt r (k s)) := by
  have a := HeightCost.depthCost big p q (fun s => (h s).le)
  exact groundCost (a.add (constant _ 1)) (HeightCost.arityCost big p q h)
    (fun s => (arity_eq big (k s)).ge)

end FccHP.FieldTable
