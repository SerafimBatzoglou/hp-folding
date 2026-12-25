module

public import FccHP.RecoverCostOptional

/-! For fixed precision the number of thresholds is fixed. Compile a finite fold over the actual ordered list of optional answers. -/
@[expose] public section
namespace FccHP.RecoverCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex)
variable {S X : Type} {src a b : S → Data} {i j k n : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Protect Threshold
variable {z : S → Format.Source} {x : ∀ s, Bits (z s).val.t}

variable {v : 1 < R} {u : ∀ s, Fin K → Option (Bits (z s).val.t)}

theorem scan (h : Output src (fun s => (z s).val.pack))
    (a : ∀ i, Output src (fun s => data (u s i))) (l : List (Fin K))
    (b : Output src (fun s => List.ofFn (x s))) :
    Output src (fun s => List.ofFn ((l.map (u s)).foldl (problem (z s)).select (x s))) := by
  induction l generalizing x with
  | nil => exact b
  | cons i l ih =>
    exact ih (x := fun s => (problem (z s)).select (x s) (u s i))
      (select (v := fun s => u s i) (z := z) (x := x) h b (a i))

def plan (v : 1 < R) (K : ℕ) (z : Format.Source) :=
  (z.val.obj.presents z.val.mode z.val.baseline z.property.2).plan v K

theorem resultCost (v : 1 < R) (h : Output src (fun s => (z s).val.pack))
    (a : ∀ i, Output src (fun s => data (u s i))) :
    Output src (fun s => List.ofFn ((plan v K (z s)).result (u s))) := by
  have b := (GateTape.objective (fun s => (z s).val) h).baseline
  refine (scan (z := z) (x := fun s => (z s).val.baseline) (u := u) h a
    (List.finRange K) b).congr ?_
  intro s
  have e : (plan v K (z s)).list (u s) = (List.finRange K).map (u s) := by
    change (List.finRange K).map (fun i => (u s i).map id) = _
    simp
  rw [Problem.Plan.result,e]
  rfl
end FccHP.RecoverCost
