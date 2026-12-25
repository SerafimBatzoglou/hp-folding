module

public import FccHP.RecoverCostBranch

/-! Reframe the ordinary paired input so both components are accessible from a common tape. -/
@[expose] public section
namespace FccHP.RecoverCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex)
variable {S X : Type} {src a b : S → Data} {i j k n : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {P : Source.Problem} {A : Source.Algorithm P}

def frame (x : Data × Data) := Batch.pack 0 x.1 x.2

open Series in
theorem framed : Nonempty (TM0ComputableInPolyTime Machine.pair id frame) := by
  have body := (Keep.raw home false).append (Keep.raw home true) (by decide)
  have w := (Series.unary (lengths home).1 (by decide)).append body (by decide)
  exact Series.machine ((Series.unary (const home 0) (by decide)).append w (by decide))
    (by decide) (by decide)

theorem split (s : S → Data × Data) :
    Output (fun x => frame (s x)) (fun x => (s x).1) ∧
    Output (fun x => frame (s x)) (fun x => (s x).2) :=
  (Batch.read (i := fun _ => 0) (a := fun x => (s x).1) (b := fun x => (s x).2)
    (input (fun x => frame (s x)))).2

theorem result (p : Output src a) (q : Output src b) :
    Output src (fun s => Machine.resultCode (Format.check (a s) (b s))) :=
  p.pair q ⟨Keep.retype Machine.scoreMachine id (fun _ => rfl) (fun _ => rfl)⟩

theorem feasible (p : Output src a) (q : Output src b) :
    Value src (fun s => flag ((Format.check (a s) (b s)).isSome = true)) := by
  refine ((constant _ 2).lt (result p q).length).congr ?_
  intro s
  rw [Machine.resultCode,Machine.encode_length]
  cases Format.check (a s) (b s) <;> simp [Scan.Program.result,flag]
end FccHP.RecoverCost
