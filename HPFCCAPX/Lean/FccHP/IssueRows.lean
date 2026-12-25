module

public import FccHP.BatchEach

/-! Compute the number of query groups and select a variable position inside the four addresses or the sixteen mask bits. -/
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

theorem groups (g : Graph src B) (t : ℕ) :
    Value src (fun s => (checksNum (B s).tests (N s) t).size) := by
  have h := Indexed.mainSize g t
  have r := (g.arity.mul g.reps).mul (constant src (Indexed.trial t).size)
  exact (h.add r).mul (constant src (reports t).schedule.size)

theorem chosen (_g : Graph src B) (t : ℕ) (n : ℕ)
    (e : ∀ s, Fin ((checksNum (B s).tests (N s) t).size*n))
    (v : Value src (fun s => (e s).val)) :
    Group src B t (fun s => (finProdFinEquiv.symm (e s)).1) ∧
    Code src (Number.fin n) (fun s => (finProdFinEquiv.symm (e s)).2) :=
  ⟨v.div (constant src n),v.mod (constant src n)⟩

theorem addressRow (g : Graph src B) (t : ℕ)
    (e : ∀ s, Fin ((checksNum (B s).tests (N s) t).size*4))
    (v : Value src (fun s => (e s).val)) :
    Output src (fun s => Format.unaries
      (GraphRow.target (B s) t (finProdFinEquiv.symm (e s)).1
        (finProdFinEquiv.symm (e s)).2).val) := by
  obtain ⟨p,r⟩ := chosen g t 4 e v
  exact r.lookup (fun j s =>
    (GraphRow.target (B s) t (finProdFinEquiv.symm (e s)).1 j).val)
    (fun j => address g p j)

end FccHP.Issue
