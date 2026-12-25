module

public import FccHP.CompareCostRows

/-! Write three separate columns, in the order prescribed by Format.circuit. -/
@[expose] public section
namespace FccHP.CompareCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Valuation Verifier Layout
open Format (Input)
open Column (reindex)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {t : S → ℕ} {T : ℕ} {R : ℚ}

open Flat (Node leftPart rightPart bits)

structure Columns (src : S → Data) (l : S → List Node) : Prop where
  left : Output src (fun s => (l s).flatMap leftPart)
  right : Output src (fun s => (l s).flatMap rightPart)
  truth : Output src (fun s => (l s).flatMap bits)

variable {l r : S → List Node}

theorem Columns.append (p : Columns src l) (q : Columns src r) :
    Columns src (fun s => l s ++ r s) :=
  ⟨(p.left.append q.left).congr (fun _ => (List.flatMap_append).symm),
   (p.right.append q.right).congr (fun _ => (List.flatMap_append).symm),
   (p.truth.append q.truth).congr (fun _ => (List.flatMap_append).symm)⟩

theorem Columns.congr (p : Columns src l) (h : ∀ s, l s = r s) : Columns src r :=
  (funext h) ▸ p

theorem Columns.raw (p : Columns src l) :
    Output src (fun s => Flat.data (l s)) :=
  (p.left.append p.right).append p.truth

theorem truth (f : S → Node) (u : ∀ x y : Bool, Value src (fun s => ((f s).op x y).toNat)) :
    Output src (fun s => bits (f s)) := by
  have a (x y : Bool) := Issue.singleton (b := fun s => (f s).op x y) (u x y)
  exact (a false false).append ((a false true).append ((a true false).append (a true true)))

theorem single (f : S → Node) (p : Value src (fun s => (f s).left))
    (q : Value src (fun s => (f s).right))
    (u : ∀ x y : Bool, Value src (fun s => ((f s).op x y).toNat)) :
    Columns src (fun s => [f s]) := by
  constructor <;> simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  · exact p
  · exact q
  · exact truth f u

end FccHP.CompareCost
