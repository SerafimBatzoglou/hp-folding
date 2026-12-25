module

public import FccHP.RuleCostNetwork

/-! Read an indexed unary field, an array boundary, or a single bit on a computed string. -/
@[expose] public section
namespace FccHP.GateTape
open Port (endpoint Fast)
open Program Series NPComplete.CookLevin Verifier
open Format (Input)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k t n m : S → ℕ} {N T M : ℕ}

theorem read (p : Output src a) (v : Value src i) :
    Value src (fun s => Access.get (a s) (i s)) := by
  have h := Series.machine (F := fun x => unaries (Access.get x.2 (Access.get x.1 0)))
    (Series.unary (Access.root (Port.field home 0)) (by decide)) (by decide) (by decide)
  exact (v.word.pair p h).congr fun s => by simp only [single]

theorem boundary (p : Output src a) (v : Value src i) :
    Value src (fun s => Access.boundary (a s) (i s)) := by
  have z := Access.count (const home 0) (Port.field home 0)
  have h := Series.machine (F := fun x =>
      unaries (Access.boundary (x.2.drop 0) (Access.get x.1 0)))
    (Series.unary z (by decide)) (by decide) (by decide)
  exact (v.word.pair p h).congr fun s => by simp only [single,List.drop_zero]

theorem atBit (p : Output src a) (v : Value src i) :
    Value src (fun s => Scan.cell (a s) (i s)) := by
  have h := Series.machine (F := fun x => unaries (Scan.cell x.2 (Access.get x.1 0)))
    (Series.unary ((Port.field home 0).read true) (by decide)) (by decide) (by decide)
  exact (v.word.pair p h).congr fun s => by simp only [single]

theorem pass (p : Output src (fun s => unaries (i s) ++ b s)) :
    Value src i ∧ Output src b :=
  ⟨(p.field 0).congr (fun _ => Port.head _ _),p.strip.congr (fun _ => Keep.strip_ok _ _)⟩

end FccHP.GateTape
