module

public import FccHP.ProjectCostRead

/-! Drop the auxiliary clause variables in exactly the order specified by the binary predicate reduction. -/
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
variable {B : ∀ s, System (n s)}
  {y : ∀ s, Clause.Assignment (Test.vars ((B s).vars*4) (B s).tests (2*4))}

theorem inputs (p : Motion.Graph src B) (w : Bits src y) :
    Bits src (fun s => Test.restrict (B s).tests (2*4) (y s)) := by
  refine PolyCost.write (f := fun s => Test.restrict (B s).tests (2*4) (y s))
    ((ClauseCost.names p).mul (constant _ 4)) (row _ ?_)
  intro X r g q i v
  exact (w.pull g q).atIndex (fun x => Test.old (B (g x)).tests (2*4) (i x)) v
end FccHP.ProjectCost
