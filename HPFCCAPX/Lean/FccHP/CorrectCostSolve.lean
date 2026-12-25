module

public import FccHP.CorrectCostReverse

/-! Polynomial time for the deterministic prime-field linear solver on arbitrary rectangular systems, including singular and inconsistent systems. -/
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
variable [∀ s, Fintype (I s)]

theorem Table.solve (p : Table src idx L) (a : Value src n) (h : Value src t) :
    Arr src (fun s i => Linear.solve (idx s) (L s) (idx s i)) := by
  let depth := fun s j => (L s).length - j
  let U := fun s j => stage (idx s) (L s) (depth s j)
  have out : Output src (fun s => answer (idx s) (U s (L s).length)) := by
    refine Stages.run p.rows (a.mul (Unary.prime h)) (fun s j => answer (idx s) (U s j))
      ?_ (fun _ _ _ => size _) ?_
    · refine (Table.initial a idx t).congr ?_
      intro s
      have d : U s 0 = [] := List.eq_nil_of_length_eq_zero (by simp [U,depth,stage_size])
      rw [d]
    intro X r g u j v b
    have c := p.pull g u
    have q := reindex a g u
    have y := reindex h g u
    have d := c.rows.sub (v.add (constant _ 1))
    have f := c.front q y d (fun x => Nat.sub_le _ _)
    refine f.back q y ?_ (b.congr ?_)
    · intro x
      rw [stage_size]
      have := (j x).isLt
      omega
    intro x
    have k : depth (g x) (j x).val = (L (g x)).length - ((j x).val+1)+1 := by
      have := (j x).isLt
      unfold depth
      omega
    dsimp only [U]
    rw [k,stage]
  refine read (u := fun s i => Linear.solve (idx s) (L s) (idx s i)) (out.congr ?_)
  intro s
  simp only [U,depth,Nat.sub_self,stage,answer]
end FccHP.CorrectCost
