module

public import FccHP.IssueMask

/-! The two complete arrays in the exact order of the materialized graph. The same raw algorithm works for every graph dimension. -/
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

structure Instance where
  size : ℕ
  graph : System size

def source (x : Instance) := GraphTape.encode x.graph

def count (t d : ℕ) (x : Instance) := (checksNum x.graph.tests x.size t).size*d

theorem length (t d : ℕ) : Value source (count t d) :=
  (groups (B := Instance.graph) (input source) t).mul (constant _ d)

theorem setup (t d : ℕ) :
    Graph (Batch.codes source (count t d)) (fun x => x.1.graph) ∧
    Value (Batch.codes source (count t d)) (fun x => x.2.val) :=
  Batch.setup source (count t d)

theorem addresses (t : ℕ) :
    Output source (fun x => GraphRow.addresses x.graph t) := by
  obtain ⟨g,v⟩ := setup t 4
  exact Batch.each (length t 4)
    (fun x j => Format.unaries (GraphRow.target x.graph t (finProdFinEquiv.symm j).1
      (finProdFinEquiv.symm j).2).val)
    (addressRow g t (fun x => x.2) v)

theorem mask (t : ℕ) :
    Output source (fun x => GraphRow.mask x.graph t) := by
  obtain ⟨g,v⟩ := setup t 16
  have w := Batch.each (length t 16)
    (fun x j => [item x.graph t j]) (maskRow g t (fun x => x.2) v)
  exact w.congr fun x => joinBits (item x.graph t)

end FccHP.Issue
