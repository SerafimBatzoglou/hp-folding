module

public import FccHP.CompareCostBlock

/-! The m comparator rows read the original m objective wires. A queried row uses its own index as a shift. -/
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

def part (R : ℚ) (l : ℕ) (p : Input) (i : Fin p.m) :=
  row p.obj.bundle p.mode (cutoff p R l) i.val

theorem right (p : Input) (i : Fin p.m) (R : ℚ) (l : ℕ) :
    (part R l p i).right = rank (p.obj.bits i) := by
  simp only [part,row,Valuation.Objective.bundle,dite_eq_left i.isLt]

theorem digits (h : 1 < R) (l : ℕ) :
    Columns Input.pack (fun p => List.ofFn (part R l p)) := by
  have w := GateTape.input
  obtain ⟨g,v⟩ := Batch.setup Input.pack Input.m
  let f := fun x : Batch.Items Input.m => x.1
  have a := GateTape.objective f g
  refine block (n := Input.m) w.width (part R l) ?_ ?_ ?_
  · exact a.circuit.inputs.add (a.circuit.gates.add v)
  · exact Value.congr w.digits (fun x => (right _ _ _ _).symm)
  · exact fun x y => gateBit a (fun x => x.2) v x y h l

end FccHP.CompareCost
