module

public import FccHP.ClauseCostFlatten

/-! Number rows by test, pattern and step. The auxiliary flag at each depth belongs to that precise test-pattern pair. -/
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

abbrev samples (w : ℕ) := (Number.fin w).arr Number.bool
abbrev moves (w : ℕ) := Number.bool.sum (Number.fin w)
abbrev slot (w : ℕ) := (samples w).prod (moves w)
abbrev rows (m w : ℕ) := ((Number.fin m).prod (samples w)).prod (moves w)

theorem fields {r : ∀ s, Test.Row (m s) W}
    (h : Value src (fun s => (Test.row (m s) W (r s)).val)) :
    Value src (fun s => (r s).1.1.val) ∧ Code src (slot W) (fun s => ((r s).1.2,(r s).2)) := by
  have x : Index src (fun s => rows (m s) W) r := h
  obtain ⟨y,z⟩ := Program.unpair (fun s => (Number.fin (m s)).prod (samples W))
    (fun _ => moves W) r (constant _ _) x
  obtain ⟨a,b⟩ := Program.unpair (fun s => Number.fin (m s))
    (fun _ => samples W) (fun s => (r s).1) (constant _ _) y
  exact ⟨a,Program.pair (fun _ => samples W) (fun _ => moves W)
    (fun s => ((r s).1.2,(r s).2)) (constant _ _) b z⟩

theorem flagCost (a : Value src v) (e : ∀ s, Fin (m s))
    (q : Value src (fun s => (e s).val)) (b : Test.Pattern W) (j : Fin (W+1)) :
    Value src (fun s => (Test.flag (v s) (e s) b j).val) := by
  have z := (constant src ((samples W).id b).val).add ((constant src (2^W)).mul q)
  exact a.add ((constant src j.val).add ((constant src (W+1)).mul z))

end FccHP.ClauseCost
