module

public import FccHP.IssueLocal

/-! Evaluate a queried slot by substituting either a computed endpoint identifier or the old test number. -/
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

def slot (A : System n) (t : ℕ) (j : Fin (checksNum A.tests n t).size)
    (x : Table.Slot Bool Unit (Report Tags Table.Symbol t)) :=
  let v := Number.node A.tests n
  Template.key v.size ((Number.tests A.tests n t).id (link A t j)).val
    (fun b => (v.id (endpoint A t j b)).val) (reports t) x

theorem slotCost (g : Graph src B) (p : Group src B t i)
    (x : Table.Slot Bool Unit (Report Tags Table.Symbol t)) :
    Value src (fun s => slot (B s) t (i s) x) := by
  let a := (reports t).arr Number.bit
  let b := ((reports t).prod (reports t)).arr Number.bit
  rcases x with ⟨j,v⟩|⟨_,v⟩
  · exact (constant src (a.id v).val).add ((constant src a.size).mul (ends g p j))
  have w := p.parts.1
  unfold Program.Index at w
  exact ((g.count.add g.arity).mul (constant src a.size)).add
    ((constant src (b.id v).val).add ((constant src b.size).mul w))

theorem address (g : Graph src B) (p : Group src B t i) (j : Fin 4) :
    Value src (fun s => (GraphRow.target (B s) t (i s) j).val) := by
  have w := (prepared g p).lookup
    (fun a s => slot (B s) t (i s) ((localize t a).atBit j))
    (fun a => slotCost g p _)
  refine w.congr ?_
  intro s
  rw [local_eq,Template.loc]
  rfl

end FccHP.Issue
