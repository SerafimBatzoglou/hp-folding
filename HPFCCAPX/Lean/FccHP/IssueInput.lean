module

public import FccHP.ProgramVector

/-! Decode a test and its fixed schedule. Read its endpoints and collect its entire predicate on pairs of reports. -/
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

def Group (src : S → Data) (B : ∀ s, System (N s)) (t : ℕ)
    (i : ∀ s, Fin (checksNum (B s).tests (N s) t).size) :=
  Value src (fun s => (i s).val)

def link (B : System n) (t : ℕ) (i : Fin (checksNum B.tests n t).size) :=
  (Template.edge B t i).1

theorem Group.parts (p : Group src B t i) :
    Program.Index src (fun s => Number.tests (B s).tests (N s) t)
      (fun s => link (B s) t (i s)) ∧
    Code src (reports t).schedule (fun s => (Template.edge (B s) t (i s)).2) := by
  refine Program.unpair (fun s => Number.tests (B s).tests (N s) t)
    (fun _ => (reports t).schedule) (fun s => Template.edge (B s) t (i s))
    (constant _ _) ?_
  unfold Group at p
  refine p.congr ?_
  intro s
  exact congrArg Fin.val ((checksNum _ _ t).id.apply_symm_apply (i s)).symm

def endpoint (B : System n) (t : ℕ) (i : Fin (checksNum B.tests n t).size) :=
  Template.endpoints (Template.graph B t) (link B t i)

theorem ends (g : Graph src B) (p : Group src B t i) (b : Bool) :
    Value src (fun s => ((Number.node (B s).tests (N s)).id (endpoint (B s) t (i s) b)).val) :=
  Indexed.test g _ p.parts.1 (.inl b)

def predicate (B : System n) (t : ℕ) (i : Fin (checksNum B.tests n t).size) :=
  (Template.graph B t).test (link B t i)

theorem table (g : Graph src B) (p : Group src B t i) :
    Code src (((reports t).prod (reports t)).arr Number.bit)
      (fun s => predicate (B s) t (i s)) :=
  Program.collect _ _ _ (fun x => Indexed.test g _ p.parts.1 (.inr x))

end FccHP.Issue
