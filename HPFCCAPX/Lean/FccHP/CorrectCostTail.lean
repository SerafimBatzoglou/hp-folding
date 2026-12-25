module

public import FccHP.CorrectCostRaise

/-! Each forward step discards exactly one row. For a nonempty state expose the head as the elimination row and keep all the transformed tail entries. -/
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

omit [∀ s, DecidableEq (I s)] in
theorem Table.uncons (p : Table src idx (fun s => A s :: L s)) :
    Line src idx A ∧ Table src idx L := by
  have y := p.get id (input _) (fun _ => ⟨0,Nat.succ_pos _⟩) (constant _ 0)
  refine ⟨y,⟨p.rows.sub (constant _ 1),?_⟩⟩
  intro X r g u i v
  exact p.get g u (fun x => (i x).succ) (v.add (constant _ 1))

theorem Table.shrinkCons (p : Table src idx (fun s => A s :: L s))
    (a : Value src n) (h : Value src t) :
    Table src idx (fun s => shrink (idx s) (A s :: L s)) := by
  obtain ⟨b,c⟩ := p.uncons
  refine ⟨c.rows.congr (fun _ => by simp [shrink]),?_⟩
  intro X r g u j v
  let i := fun x => (j x).cast (List.length_map (f := lower (idx (g x)) (A (g x))))
  have d := c.get g u i v
  refine ((b.pull g u).lowerCost d (reindex a g u) (reindex h g u)).congr ?_
  intro x
  have eq (l : List (Row (F (t (g x))) (I (g x)))) (k : Row (F (t (g x))) (I (g x)))
      (d : Fin (l.map (lower (idx (g x)) k)).length) :
      lower (idx (g x)) k (l.get (d.cast (List.length_map _))) =
        (l.map (lower (idx (g x)) k)).get d := by simp
  exact eq (L (g x)) (A (g x)) (j x)

omit [∀ s, DecidableEq (I s)] in
theorem cons_eq (e : ∀ s, 0 < (L s).length) :
    L = fun s => (L s).head (List.ne_nil_of_length_pos (e s)) :: (L s).tail := by
  funext s
  exact (List.cons_head_tail _).symm
end FccHP.CorrectCost
