module

public import FccHP.ProjectCostBest

/-! All copies of a fixed threshold supply candidate assignments. Use the actual repeated-graph numbering and the exact best-copy scan. -/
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

open Clause Graded
variable {v l : S → Fin K → ℕ} {A : ∀ s i, Formula (v s i) (l s i)}
  {r₀ : ℕ} {c : ∀ s, Selection (total r₀ (sizes (l s)))}

theorem candidate (a : ∀ i, ClauseCost.Plan src (fun s => A s i)) (b : Physical.Packing src c)
    (i : Fin K) : Bits src (fun s => candidates (A s) r₀ (c s) i) := by
  have f : RepeatCost.Array src (fun s => sizes (l s)) :=
    fun j => (TorusCost.compile (TripleCost.compile (a j))).count
  let x := fun s j => assignment (A s i) (Tripartite.localPack r₀ (sizes (l s)) (c s) i j)
  refine pickCost (a i) (RepeatCost.copiesCost r₀ f i) x ?_
  intro X r z q j v
  have u := localCost (r := r₀) (f := fun y => sizes (l (z y))) (j₀ := j)
    (fun k => reindex (f k) z q) i v (b.pull z q)
  have e := (a i).pull z q
  exact PolyCost.write (f := fun y => x (z y) (j y)) e.vars (decodeCost e u)
end FccHP.ProjectCost
