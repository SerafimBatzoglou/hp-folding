module

public import FccHP.CorrectCostForward

/-! The reverse tape stores the full solution vector, including free coordinates. Invoke a fresh forward pass for the requested pivot row. -/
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

open Linear (solve)

def answer {J : Type} [Fintype J] [DecidableEq J] (e : Fin N ≃ J)
    (l : List (Row (F K) J)) := array (fun i => solve e l (e i))

theorem Table.back (p : Table src idx L) (a : Value src n) (h : Value src t)
    (e : ∀ s, 0 < (L s).length)
    (q : Output src (fun s => answer (idx s) (shrink (idx s) (L s)))) :
    Output src (fun s => answer (idx s) (L s)) := by
  have y := read (u := fun s j => solve (idx s) (shrink (idx s) (L s)) (idx s j)) q
  let u := fun s => (L s).head (List.ne_nil_of_length_pos (e s))
  have b : Line src idx u := by
    rw [cons_eq e] at p
    exact p.uncons.1
  have v := b.raiseCost (x := fun s => solve (idx s) (shrink (idx s) (L s))) y a h
  refine (v.write a).congr ?_
  intro s
  have g : solve (idx s) (L s) =
      raise (idx s) (u s) (solve (idx s) (shrink (idx s) (L s))) := by
    have w := solve_cons (idx s) (u s) ((L s).tail)
    have k : u s :: (L s).tail = L s := List.cons_head_tail _
    rw [k] at w
    exact w
  rw [answer,g]

theorem Table.initial (a : Value src n) (idx : ∀ s, Fin (n s) ≃ I s) (t : S → ℕ) :
    Output src (fun s => answer (idx s) ([] : List (Row (F (t s)) (I s)))) := by
  have b : Arr src (fun s (_ : Fin (n s)) => (0 : F (t s))) := ⟨fun _ _ _ _ => zero _ _⟩
  exact (b.write a).congr fun s => by rw [answer,solve_nil]
end FccHP.CorrectCost
