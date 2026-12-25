module

public import FccHP.ProjectCostChosen

/-! Test coverage of every potential damaged edge and the marked face using the exact recovery rule. The position and side ranges are fixed. -/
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

open Torus
variable {Z : ∀ s, Scheme (n s) (m s)} {w : ∀ s, Selection (count (n s) (m s))}
  {k₀ l₀ r₀ : ∀ s, Torus.Index (n s) (m s)} {i₀ : ∀ s, Fin (m s)}
  {a₀ b₀ : ∀ s, Arc (n s) (m s)}

theorem inPool (a : TripleCost.Plan src Z) (b : Known src a₀) :
    Holds src (fun s => a₀ s ∈ pool (Z s)) := by
  let H := fun s d => ∃ i, Torus.row (Z s) d i = a₀ s
  have e := (TorusCost.compile a).count
  have c : Holds src (fun s => ∃ d, H s d) := by
    refine finite (H := H) ?_
    intro d
    refine existsFin (H := fun s i => Torus.row (Z s) d i = a₀ s) e ?_
    intro X w g q i v
    exact (knownRow (k₀ := i) (TorusCost.pull a g q) d v).eq (b.pull g q)
  exact c.iff fun _ => by simp [pool,readAt,H]

theorem hole (a : TripleCost.Plan src Z) (p : Physical.Packing src w) (b : Known src a₀) :
    Holds src (fun s => a₀ s ∈ holes (Z s) (chosen (Z s) (w s))) := by
  have y := search (Z := Z) p (fun s f => a₀ s ∈ f)
    (fun g q k b' d v l => inFace (k₀ := k) (l₀ := fun j => (d j).1)
      (r₀ := fun j => (d j).2) (TorusCost.pull a g q) b' v l (b.pull g q))
  exact ((inPool a b).and y.not).iff fun _ => by simp [holes]

theorem torus (a : TripleCost.Plan src Z) (p : Physical.Packing src w)
    (i : Value src (fun s => (i₀ s).val)) :
    Holds src (fun s => i₀ s ∈ recoverScan (Z s) (w s)) := by
  let H := fun s (x : Point) (d : Side) =>
    down x ∧ up (across x d) ∧ arc (Z s) (i₀ s) x d ∈ holes (Z s) (chosen (Z s) (w s))
  have b : Holds src (fun s => ∃ x d, H s x d) :=
    finite (H := fun s x => ∃ d, H s x d) (fun x => finite (H := fun s d => H s x d)
      (fun d => (Holds.constant src _).and
        ((Holds.constant src _).and (hole a p (knownArc a i x d)))))
  refine (b.not.and (hasLower a p i (0,2))).iff ?_
  intro s
  simp [recoverScan_eq,recover,extract,Retain,broken,Damaged,H]
end FccHP.ProjectCost
