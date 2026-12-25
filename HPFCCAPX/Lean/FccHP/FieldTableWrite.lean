module

public import FccHP.FieldTableLayout

/-! A level with polynomial-time field operations has a polynomial-time table writer. Every table entry is generated from its two indices. -/
@[expose] public section
namespace FccHP.FieldTable
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Tower QuadraticAlgebra
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {L : ∀ s, Level (k s)}

theorem Ops.matrix (p : Ops src L) (b : Bool) :
    Output src (fun s => FieldTable.matrix (L s) b) := by
  refine Column.array (p.card.mul p.card) (fun s => cell (L s) b) ?_
  let n := fun s => size (k s) * size (k s)
  let g := fun x : Batch.Items n => x.1
  let pair := fun x : Batch.Items n => (finProdFinEquiv.symm x.2 :
    Fin (size (k x.1)) × Fin (size (k x.1)))
  obtain ⟨u,v⟩ := Batch.setup src n
  have w := reindex p.card g u
  refine p.apply g u b (fun x => (L (g x)).number (pair x).1)
    (fun x => (L (g x)).number (pair x).2) ?_ ?_
  · exact (v.div w).congr fun x => by rw [idOf,Equiv.symm_apply_apply]; rfl
  exact (v.mod w).congr fun x => by rw [idOf,Equiv.symm_apply_apply]; rfl

theorem Ops.write (p : Ops src L) : Output src (fun s => data (L s)) :=
  p.card.word.append (Output.append p.zero (Output.append p.one
    (Output.append p.mark ((p.matrix false).append (p.matrix true)))))

end FccHP.FieldTable
