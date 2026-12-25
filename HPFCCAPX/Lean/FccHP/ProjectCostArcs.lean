module

public import FccHP.ProjectCostCopies

/-! Uniform predicates on the fixed torus and equality of directed arcs by their two vertex identifiers. -/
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

theorem finite {D : Type} [Fintype D] {H : S → D → Prop}
    (a : ∀ y, Holds src (fun s => H s y)) : Holds src (fun s => ∃ y, H s y) := by
  classical
  suffices ∀ l : Finset D, Holds src (fun s => ∃ y ∈ l, H s y) from
    (this Finset.univ).iff fun _ => by simp
  intro l
  induction l using Finset.induction_on with
  | empty => exact (Holds.constant src False).iff fun _ => by simp
  | insert i l _ ih => exact ((a i).or ih).iff fun _ => by simp

theorem allFixed {D : Type} [Fintype D] {H : S → D → Prop}
    (a : ∀ y, Holds src (fun s => H s y)) : Holds src (fun s => ∀ y, H s y) :=
  (finite (H := fun s y => ¬ H s y) (fun i => (a i).not)).not.iff fun _ => by simp

def Known (src : S → Data) (a : ∀ s, Arc (n s) (m s)) :=
  ∀ b, Value src (fun s => TorusCost.key b (a s))

theorem Known.eq (p : Known src a₀) (q : Known src b₀) : Holds src (fun s => a₀ s = b₀ s) := by
  refine ((holds ((p false).eq (q false))).and (holds ((p true).eq (q true)))).iff ?_
  intro s
  simp only [TorusCost.key,TorusCost.side,Bool.false_eq_true,ite_false,ite_true,
    ← Fin.ext_iff,Equiv.apply_eq_iff_eq]
  exact Prod.ext_iff.symm

theorem Known.pull (p : Known src a₀) {r : X → Data} (g : X → S)
    (u : Output r (fun x => src (g x))) : Known r (fun x => a₀ (g x)) :=
  fun b => reindex (p b) g u

theorem knownRow (a : TripleCost.Plan src Z) (d : Side)
    (k : Value src (fun s => (k₀ s).val)) : Known src (fun s => Torus.row (Z s) d (k₀ s)) :=
  fun b => (TorusCost.read a d b).atRow id (input _) k₀ k

theorem knownArc (a : TripleCost.Plan src Z) (i : Value src (fun s => (i₀ s).val))
    (x : Point) (d : Side) : Known src (fun s => arc (Z s) (i₀ s) x d) := by
  intro b
  cases b
  · exact TorusCost.tagCost a i₀ i (dart x d).1
  exact TorusCost.tagCost a i₀ i (dart x d).2
end FccHP.ProjectCost
