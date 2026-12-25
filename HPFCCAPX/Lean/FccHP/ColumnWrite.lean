module

public import FccHP.LimitTester

/-! A recipe for the individual fields of a graph suffices to write each variable-length column. -/
@[expose] public section
namespace FccHP.Column
open Port (endpoint Fast)
open Program GraphTape NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {n v N : S → ℕ} {d t : ℕ}

def Read (src : S → Data) (n : S → ℕ) (f : ∀ s, Fin (n s) → ℕ) :=
  Value (Batch.codes src n) (fun x => f x.1 x.2)

theorem array (p : Value src n) (f : ∀ s, Fin (n s) → Fin (v s))
    (h : Read src n (fun s j => (f s j).val)) :
    Output src (fun s => Access.array (f s)) := by
  have z := Batch.each p (fun s j => unaries (f s j).val) h
  exact z.congr fun s => by rw [Access.array,Flat.rows]; rfl

theorem bits (f : S → Fin d → Table.Bit)
    (h : ∀ j, Code src Number.bit (fun s => f s j)) :
    Output src (fun s => Access.bits (f s)) := by
  induction d with
  | zero => exact Batch.empty src
  | succ d ih =>
    have p := h 0
    unfold Code at p
    have w := Issue.singleton (b := fun s => Iterate.flag (f s 0))
      (p.congr (fun s => (Motion.bit _).symm))
    exact w.append (ih (fun s i => f s i.succ) (fun i => h i.succ))

theorem matrix (p : Value src n) (f : ∀ s, Fin (n s) → Fin d → Table.Bit)
    (h : ∀ j, Read src n (fun s i => (Number.bit.id (f s i j)).val)) :
    Output src (fun s => Access.matrix (f s)) := by
  have b := bits (src := Batch.codes src n) (fun x => f x.1 x.2) h
  have z := Batch.each p (fun s i => Access.bits (f s i)) b
  exact z.congr fun s => by rw [Access.matrix,Flat.rows]; rfl

end FccHP.Column
