module

public import FccHP.CompareCostFamily

/-! Access the dimension, endpoint and acceptance columns of a computed graph. Predicate entries use the precise numbering of the amplified table. -/
@[expose] public section
namespace FccHP.ClauseCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Clause
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l t : S → ℕ} {T W : ℕ} {R : ℚ}
variable {G : ∀ s, Iterate.System (n s)} {F : ∀ s, Formula (v s) (l s)}

theorem access {f : Data → ℕ → ℕ} (h : Access.Reader f)
    (p : Output src a) (q : Value src i) :
    Value src (fun s => f (a s) (i s)) := by
  refine ((q.word.take q).pair p h).congr ?_
  intro s
  have w : (unaries (i s)).length = i s+1 := Format.length_nat _
  simp [Access.answer,w]

theorem names (p : Motion.Graph src G) : Value src (fun s => (G s).vars) :=
  (p.raw.field 1).congr fun _ => (Access.dimensions _).2.1

variable {e : ∀ s, Fin (G s).tests}

theorem left (p : Motion.Graph src G) (q : Value src (fun s => (e s).val)) :
    Value src (fun s => ((G s).src.graph.left (e s)).val) :=
  (access Access.readers.1 p.raw q).congr fun _ => Access.left _ _

theorem right (p : Motion.Graph src G) (q : Value src (fun s => (e s).val)) :
    Value src (fun s => ((G s).src.graph.right (e s)).val) :=
  (access Access.readers.2.1 p.raw q).congr fun _ => Access.right _ _

theorem answer (p : Motion.Graph src G) (q : Value src (fun s => (e s).val))
    (z : Table.Symbol × Table.Symbol) :
    Value src (fun s => (decide ((G s).src.graph.test (e s) z = 1)).toNat) := by
  refine (Motion.test p q z).congr ?_
  intro s
  rw [Access.predicate]
  generalize (G s).src.graph.test (e s) z = r
  fin_cases r <;> rfl

end FccHP.ClauseCost
