module

public import FccHP.PathCostTrace

/-! Reduction of the entire forward running-time proof to the concrete one-level polynomial and field calculation. -/
@[expose] public section
namespace FccHP.PathCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ}

theorem access {big : Large r} (h : Stage big) : WordPrint.Access big := by
  intro X w n p i a z b j
  let x := fun s => Node.mk (height big (n s)) (Tripartite.rootID big (i s)) (z s)
  have v := trace h p x (fun _ => rfl) (b.word.append (root big p i a))
  exact (GateTape.atBit v (constant w j.val)).congr fun s =>
    Scan.read_cell (Tape.encode big (n s) (i s) (z s)) j

theorem encoder {P : Source.Problem} (A : Source.Algorithm P)
    (h : ∀ r, ∀ big : Large r, Stage big) (v : 1 < R) :
    ∃ f, Fast f ∧ ∀ u, P.valid u → f u = A.instanceMap v u :=
  WordPrint.encoder A (fun r big => access (h r big)) v

end FccHP.PathCost
