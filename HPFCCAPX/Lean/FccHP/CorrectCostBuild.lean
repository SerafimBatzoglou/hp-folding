module

public import FccHP.CorrectCostSolve

/-! Write the rows of a system indexed by evaluation points, including a separately specified first equation. -/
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

theorem ofFn (a : Value src m) (f : ∀ s, Fin (m s) → Row (F (t s)) (I s))
    (p : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun x => src (g x)) →
      ∀ i : ∀ x, Fin (m (g x)), Value r (fun x => (i x).val) →
      Line r (fun x => idx (g x)) (fun x => f (g x) (i x))) :
    Table src idx (fun s => List.ofFn (f s)) := by
  refine ⟨a.congr (fun _ => List.length_ofFn.symm),?_⟩
  intro X r g h i q
  let j := fun x => (i x).cast List.length_ofFn
  exact (p g h j q).congr fun x => by simp [j]; rfl

theorem Line.branch {H : S → Prop} [DecidablePred H] (p : Value src (fun s => flag (H s)))
    (a : Value src n)
    (q : Line (fun y : Subtype H => src y.val) (fun y => idx y.val) (fun y => A y.val))
    (b : Line (fun y : {s // ¬H s} => src y.val) (fun y => idx y.val) (fun y => A y.val)) :
    Line src idx A := by
  refine ⟨RecoverCost.branch p q.rhs.val.word b.rhs.val.word,?_⟩
  apply read
  exact RecoverCost.branch p (q.data.write (a.pre Subtype.val)) (b.data.write (a.pre Subtype.val))

theorem Table.cons (p : Table src idx L) (a : Value src n) (b : Line src idx A) :
    Table src idx (fun s => A s :: L s) := by
  refine ⟨p.rows.add (constant _ 1),?_⟩
  intro X r g h j v
  let H := fun x => (j x).val = 0
  refine Line.branch (H := H) (v.eq (constant _ 0)) (reindex a g h) ?_ ?_
  · let l := fun y : Subtype H => y.val
    refine (b.pull (fun y => g (l y)) (h.pre l)).congr ?_
    intro y
    have e : j y.val = ⟨0,Nat.succ_pos _⟩ := Fin.ext y.property
    rw [e]
    rfl
  · let l := fun y : {x // ¬ H x} => y.val
    let i := fun y => (j (l y)).pred (fun e => y.property (congrArg Fin.val e))
    refine (p.get (fun y => g (l y)) (h.pre l) i ((v.pre l).sub (constant _ 1))).congr ?_
    intro y
    have e : (i y).succ = j y.val := Fin.succ_pred _ _
    rw [← e]
    rfl
end FccHP.CorrectCost
