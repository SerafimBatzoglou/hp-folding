module

public import FccHP.CorrectCostTail

/-! Run the forward elimination steps to any requested depth up to the number of equations. The capped payload holds one matrix. -/
@[expose] public section
namespace FccHP.CorrectCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Protect ProbeCost
open Physical (Rows Holds holds every le)
variable {S X : Type} {src a b : S → Data} {i j k t n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Protect.Linear (Row)
variable {I : S → Type} {idx : ∀ s, Fin (n s) ≃ I s}
  {L : ∀ s, List (Row (F (t s)) (I s))} {A B : ∀ s, Row (F (t s)) (I s)}
  {x : ∀ s, I s → F (t s)}
variable [∀ s, DecidableEq (I s)]

theorem Table.shrinkCost (p : Table src idx L) (a : Value src n) (h : Value src t)
    (e : ∀ s, 0 < (L s).length) :
    Table src idx (fun s => shrink (idx s) (L s)) := by
  rw [cons_eq e] at p ⊢
  exact p.shrinkCons a h

theorem Table.front (p : Table src idx L) (a : Value src n) (h : Value src t)
    (v : Value src k) (e : ∀ s, k s ≤ (L s).length) :
    Table src idx (fun s => stage (idx s) (L s) (k s)) := by
  let U := fun s j => stage (idx s) (L s) j
  have m := p.rows
  have q := Unary.prime h
  have b : Value src (fun s => cap (t s) (L s).length (n s)) :=
    ((constant src 2).add ((constant _ 2).mul (m.mul q))).add ((m.mul a).mul q)
  have len (s : S) (j : ℕ) : (U s j).length = (L s).length-j := stage_size _ _ _
  refine parse a ((m.sub v).congr (fun s => (len s _).symm)) ?_
  refine Stages.run v b (fun s j => tape (idx s) (U s j)) (p.write a)
    (fun s j _ => fitTape _ _ ((len s j).le.trans (Nat.sub_le _ _))) ?_
  intro X r g y j w z
  have d := reindex a g y
  have C : Table r (fun x => idx (g x)) (fun x => U (g x) (j x).val) :=
    parse d (((reindex m g y).sub w).congr (fun x => (len _ _).symm)) z
  refine (C.shrinkCost d (reindex h g y) ?_).write d
  intro x
  rw [len]
  exact Nat.sub_pos_of_lt ((j x).isLt.trans_le (e (g x)))
end FccHP.CorrectCost
