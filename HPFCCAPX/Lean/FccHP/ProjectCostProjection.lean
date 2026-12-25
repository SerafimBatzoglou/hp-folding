module

public import FccHP.ProjectCostRestrict

/-! The complete Boolean projection from the recovered repeated packing to the exact received word, on every circuit input. -/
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

open Physical (Projection countEdges levelSize)

theorem projection (v : 1 < R) (K u : ℕ) : Projection R K u := by
  intro S src z a w b i
  let L := Compare.target 16
  let B := fun s => ClauseCost.tests R K L (z s)
  let A := fun s => ClauseCost.formulas (B s)
  let y := fun s => Clause.candidates (A s) (levelSize K u) (w s) i
  have c : ∀ j, ClauseCost.Plan src (fun s => A s j) :=
    fun j => ClauseCost.fromInput (p := z) a (j := fun _ => j) (constant src j.val) v
      (Compare.target_positive 16)
  have d : Bits src y := candidate (A := A) (r₀ := levelSize K u) c b i
  have p : Motion.Graph src (fun s => B s i) :=
    CompareCost.generate (p := z) a (j := fun _ => i) (constant src i.val) v
      (Compare.target_positive 16)
  have f := ClauseCost.compile p
  have e := vote (q := y) f d
  have t := (GateTape.objective z a).circuit.inputs
  exact observeCost (B := fun s => B s i) p (inputs p e) t

theorem realize (A : Source.Algorithm P) (v : 1 < R) : Nonempty (Stream.Realization A v) :=
  CorrectCost.realize A v (fun _ => projection v _ _)
end FccHP.ProjectCost
