module

public import FccHP.ProjectCostVote

/-! Read a protected input from the exact amplified assignment by retrieving the addressed four-bit block and applying the input truth table. -/
@[expose] public section
namespace FccHP.ProjectCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Physical (Rows Holds holds every existsFin allCells someCell le Cell)
open ProbeCost (row tally)
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Iterate (System)
variable {B : ∀ s, System (Protect.length (n s))}
  {y : ∀ s, Clause.Assignment ((B s).vars*4)}

def observe (G : System (Protect.length N)) (w : Clause.Assignment (G.vars*4)) :=
  Protect.view G.inputs (Test.Symbols.decode G.codec w)

theorem atInput (p : Motion.Graph src B) (i : ∀ s, Fin (Protect.length (n s)))
    (v : Value src (fun s => (i s).val)) :
    Value src (fun s => ((B s).src.atInput (i s)).val) :=
  (ClauseCost.access Access.readers.2.2.1 p.raw v).congr (fun _ => Access.designated _ _)

theorem observeOne (p : Motion.Graph src B) (w : Bits src y)
    (i : ∀ s, Fin (Protect.length (n s))) (v : Value src (fun s => (i s).val)) :
    Value src (fun s => (observe (B s) (y s) (i s)).toNat) := by
  let j := fun s => (B s).src.atInput (i s)
  have t := atInput p i v
  have u : WordPrint.Digits src (fun s => Test.Symbols.block 4 (y s) (j s)) :=
    fun k => w.atIndex (fun s => finProdFinEquiv (j s,k))
      ((constant _ k.val).add ((constant _ 4).mul t))
  refine (Physical.Fixed.vector u).value (fun d s =>
    (Iterate.flag ((B s).src.read (i s) ((Iterate.booleans 4).symm d))).toNat) ?_
  intro d
  exact (Motion.read p (i := i) v ((Iterate.booleans 4).symm d)).lookup
    (fun b _ => (Iterate.flag b).toNat) (fun _ => constant _ _)

theorem observeCost (p : Motion.Graph src B) (w : Bits src y)
    (h : Value src n) :
    Bits src (fun s => observe (B s) (y s)) := by
  refine PolyCost.write (f := fun s => observe (B s) (y s)) (Unary.length h) (row _ ?_)
  intro X r g u i v
  have b : Motion.Graph r (fun x => B (g x)) := GateTape.post p.raw g u
  exact observeOne (B := fun x => B (g x)) b (w.pull g u) i v
end FccHP.ProjectCost
