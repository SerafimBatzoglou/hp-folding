module

public import FccHP.ProjectCostDecode

/-! Count failed clauses against a computed assignment, preserving the original sign convention for all three literals. -/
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

def Bits (src : S → Data) (y : ∀ s, Assignment (v s)) :=
  Output src (fun s => List.ofFn (y s))

theorem Bits.pull (p : Bits src y) {r : X → Data} (g : X → S)
    (u : Output r (fun x => src (g x))) : Bits r (fun x => y (g x)) :=
  GateTape.post p g u

theorem Bits.atIndex (p : Bits src y) (i : ∀ s, Fin (v s))
    (q : Value src (fun s => (i s).val)) :
    Value src (fun s => (y s (i s)).toNat) :=
  (GateTape.atBit p q).congr (fun _ => Scan.read_cell _ _)

theorem good (a : ClauseCost.Plan src F) (p : Bits src y)
    (i : ∀ s, Fin (l s)) (b : Value src (fun s => (i s).val)) :
    Holds src (fun s => Good (F s) (y s) (i s)) := by
  refine finite (H := fun s d => y s ((F s).name (i s,d)) = (F s).sign (i s,d)) ?_
  intro d
  have c := p.atIndex (fun s => (F s).name (i s,d)) ((a.name d).atRow id (input _) i b)
  refine (holds (c.eq ((a.sign d).atRow id (input _) i b))).iff ?_
  intro s
  simp only [id_eq]
  cases y s ((F s).name (i s,d)) <;> cases (F s).sign (i s,d) <;> decide

theorem failureCount (a : ClauseCost.Plan src F) (p : Bits src y) :
    Value src (fun s => (failures (F s) (y s)).card) := by
  have h : Rows src (fun s i => ¬ Good (F s) (y s) i) :=
    ⟨fun g u j b => (good (a.pull g u) (p.pull g u) j b).not⟩
  exact (h.count a.count).congr fun s => by simp only [failures,Finset.card_filter,Physical.mark_eq,flag]
end FccHP.ProjectCost
