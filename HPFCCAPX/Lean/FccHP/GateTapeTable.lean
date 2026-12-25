module

public import FccHP.GateTapeArray

/-! Flatten a binary gate table with false before true in both arguments. Locate the next wire after exactly four bits per gate. -/
@[expose] public section
namespace FccHP.GateTape
open Port (endpoint Fast)
open Program Series NPComplete.CookLevin Verifier
open Format (Input)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k t n m : S → ℕ} {N T M : ℕ}

def offset (x y : Bool) := 2*x.toNat+y.toNat

theorem lookup (f : Fin N → Bool → Bool → Bool) (a : Data) (i : Fin N) (x y : Bool) :
    Scan.cell (truth f ++ a) (i.val*4+offset x y) = (f i x y).toNat := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change Scan.cell ((Format.truth.write (f 0) ++ truth (fun j : Fin n => f j.succ)) ++ a) _ = _
    rw [List.append_assoc]
    cases i using Fin.cases with
    | zero => cases x <;> cases y <;> rfl
    | succ j =>
      rw [Fin.val_succ,Nat.succ_mul,Nat.add_comm (j.val*4),Nat.add_assoc,Access.drop_cell]
      rw [← Format.length_truth (f 0),List.drop_left,Format.length_truth]
      exact ih _ j

theorem truthCost (p : Value src n) (f : ∀ s, Fin (n s) → Bool → Bool → Bool)
    (q : Output src (fun s => truth (f s) ++ b s)) :
    (∀ x y, Column.Read src n (fun s j => (f s j x y).toNat)) ∧ Output src b := by
  constructor
  · intro x y
    obtain ⟨u,v⟩ := Batch.setup src n
    have z := (v.mul (constant _ 4)).add (constant _ (offset x y))
    exact (atBit (post q (fun x : Batch.Items n => x.1) u) z).congr
      (fun a => lookup _ _ a.2 x y)
  refine (q.drop (p.mul (constant _ 4))).congr ?_
  intro s
  rw [← truthLen (f s),List.drop_left]

end FccHP.GateTape
