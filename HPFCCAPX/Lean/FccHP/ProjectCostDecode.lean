module

public import FccHP.ProjectCostTorus

/-! Decode the Boolean value at one variable by testing membership of all corresponding false choices. -/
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

open Clause
variable {l v : S → ℕ} {F : ∀ s, Formula (v s) (l s)}
  {w : ∀ s, Selection (Torus.count (6*l s) (21*l s))}
  {y : ∀ s, Assignment (v s)}

def assignment (F : Formula M N) (w : Selection (Torus.count (6*N) (21*N))) :=
  decode F (Torus.recoverScan (scheme F) w)

theorem decodeCost (a : ClauseCost.Plan src F) (p : Physical.Packing src w) :
    Read src v (fun s i => (assignment (F s) (w s) i).toNat) := by
  refine row _ ?_
  intro X r z u j b
  let H := fun x (d : Occ (l (z x))) => (F (z x)).name d = j x ∧
    choice d false ∈ Torus.recoverScan (scheme (F (z x))) (w (z x))
  have g : Holds r (fun x => ∃ d, H x d) := by
    refine someCell (H := H) (reindex a.count z u) (constant r 3) ?_
    intro Y m o q d e f
    have h := GateTape.post u o q
    have t := a.pull (fun s => z (o s)) h
    have k : Value m (fun s => (Split.var (d s)).val) := f.add ((constant m 3).mul e)
    have k' : Value m (fun s => (choice (d s) false).val) :=
      (constant m 0).add ((constant m 2).mul k)
    have l := torus (i₀ := fun s => choice (d s) false) (TripleCost.compile t)
      (p.pull _ h) k'
    exact (Physical.equal (t.atSlot d k).1 (reindex b o q)).and l
  refine (g.out.choose (constant _ 0) (constant _ 1)).congr ?_
  intro x
  unfold H assignment decode
  split <;> rfl
end FccHP.ProjectCost
