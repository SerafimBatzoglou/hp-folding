module

public import FccHP.IssueInput

/-! The endpoint number decides whether a pin is present, even when both formal endpoints become the same copy. -/
@[expose] public section
namespace FccHP.Issue
open Program Motion Mix Normalize Power Compare GraphRow
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S : Type} {src : S → Data} {N : S → ℕ} {B : ∀ s, System (N s)}
variable {t n : ℕ} {i : ∀ s, Fin (checksNum (B s).tests (N s) t).size}

def free (m n : ℕ) (x : Node m n) :=
  decide (((Number.node m n).id x).val < Normalize.count m n)

def label (t : ℕ) (b : Bool) : Option (Table.Bit → Report Tags Table.Symbol t) :=
  if b then none else some (Compare.tag Iterate.binary t)

theorem pin (m n t : ℕ) (x : Node m n) :
    label t (free m n x) = Compare.pins Table.Symbol m n t Iterate.binary x := by
  cases x with
  | inl j =>
    change label t (decide (j.val < Normalize.count m n)) = Option.none
    rw [decide_eq_true j.isLt]
    rfl
  | inr j =>
    change label t (decide (Normalize.count m n+j.val < Normalize.count m n)) = some _
    rw [decide_eq_false (not_lt.mpr (Nat.le_add_right _ _))]
    rfl

def bits (A : System n) (t : ℕ) (j : Fin (checksNum A.tests n t).size) (b : Bool) :=
  free A.tests n (endpoint A t j b)

theorem boolFlag (b : Bool) :
    Scan.flag (b = true) = (Number.bool.id b).val := by cases b <;> rfl

theorem flags (g : Graph src B) (p : Group src B t i) :
    Code src (Number.bool.arr Number.bool) (fun s => bits (B s) t (i s)) := by
  refine Program.collect _ _ _ (fun b => ?_)
  refine ((ends g p b).lt g.count).congr ?_
  intro s
  simp only [← boolFlag,bits,free,decide_eq_true_eq]

end FccHP.Issue
