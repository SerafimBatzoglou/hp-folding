module

public import FccHP.IssueRows

/-! Convert a unary zero or one to the single matching bit, including a final false bit. -/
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

theorem singleton {b : S → Bool} (p : Value src (fun s => (b s).toNat)) :
    Output src (fun s => [b s]) :=
  (p.word.take (constant src 1)).congr (fun s => by cases b s <;> rfl)

def item (A : System n) (t : ℕ) (e : Fin ((checksNum A.tests n t).size*16)) :=
  GraphRow.pass A t (finProdFinEquiv.symm e).1 (Number.symbol.id.symm (finProdFinEquiv.symm e).2)

theorem maskRow (g : Graph src B) (t : ℕ)
    (e : ∀ s, Fin ((checksNum (B s).tests (N s) t).size*16))
    (v : Value src (fun s => (e s).val)) :
    Output src (fun s => [item (B s) t (e s)]) := by
  obtain ⟨p,r⟩ := chosen g t 16 e v
  apply singleton
  exact r.lookup (fun j s => (GraphRow.pass (B s) t
    (finProdFinEquiv.symm (e s)).1 (Number.symbol.id.symm j)).toNat)
    (fun j => maskBit g p (Number.symbol.id.symm j))

theorem joinBits (v : Fin n → Bool) :
    Series.join (fun j => [v j]) = List.ofFn v := by
  induction n with
  | zero => simp [Series.join]
  | succ n ih =>
    rw [Series.join,List.ofFn_succ,List.flatten_cons,List.ofFn_succ (f := v)]
    exact congrArg (List.cons (v 0)) (ih (fun i => v i.succ))

end FccHP.Issue
