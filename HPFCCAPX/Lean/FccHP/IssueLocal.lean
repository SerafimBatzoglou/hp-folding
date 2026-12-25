module

public import FccHP.IssuePins

/-! Every input to the local query other than its eventual numeric substitution comes from a fixed finite alphabet. -/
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

def choices (t : ℕ) :=
  (((reports t).prod (reports t)).arr Number.bit).prod
    ((Number.bool.arr Number.bool).prod (reports t).schedule)

abbrev Choice (t : ℕ) :=
  (Indexed.Pair t → Table.Bit) × (Bool → Bool) × Table.Schedule
    (Report Tags Table.Symbol t) (Report Tags Table.Symbol t)

def args (A : System n) (t : ℕ) (j : Fin (checksNum A.tests n t).size) : Choice t :=
  (predicate A t j,bits A t j,(Template.edge A t j).2)

def localize (t : ℕ) (x : Choice t) :=
  Template.template x.1 (fun b => label t (x.2.1 b)) x.2.2

theorem local_eq (A : System n) (t : ℕ) (j : Fin (checksNum A.tests n t).size) :
    localize t (args A t j) = Template.localQuery A t j := by
  simp only [localize,args,bits,pin]
  rfl

theorem prepared (g : Graph src B) (p : Group src B t i) :
    Code src (choices t) (fun s => args (B s) t (i s)) := by
  have v := Motion.join (flags g p) p.parts.2
    ((Number.bool.arr Number.bool).prod (reports t).schedule) Prod.mk
  exact Motion.join (table g p) v (choices t) Prod.mk

theorem maskBit (g : Graph src B) (p : Group src B t i) (x : Table.Symbol) :
    Value src (fun s => (GraphRow.pass (B s) t (i s) x).toNat) := by
  have w := (prepared g p).lookup (fun a _ => ((localize t a).check x).toNat)
    (fun _ => constant _ _)
  exact w.congr fun s => by rw [local_eq,Template.accepts]

end FccHP.Issue
