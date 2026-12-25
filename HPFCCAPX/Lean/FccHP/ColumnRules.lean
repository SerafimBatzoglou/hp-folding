module

public import FccHP.ColumnSum

/-! Four-place Boolean networks need only their numbered wire addresses and the sixteen outputs of each rule. -/
@[expose] public section
namespace FccHP.Column
open Port (endpoint Fast)
open Program GraphTape NPComplete.CookLevin Verifier
open Verifier.Net (row)
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {n v N : S → ℕ} {d t : ℕ}
variable {V I : S → Type} {G : ∀ s, Net (V s) (I s) (N s)}

structure Rules (src : S → Data) (G : ∀ s, Net (V s) (I s) (N s)) : Prop where
  inputs : Value src N
  wires : Value src (fun s => (G s).wires.size)
  rows : Value src (fun s => (G s).rows.size)
  entry : Read src N (fun s j => ((G s).wires.id ((G s).entry j)).val)
  names : ∀ k, Family src (fun s => (G s).rows)
    (fun s j => ((G s).wires.id (((G s).rule j).name k)).val)
  accepts : ∀ a, Family src (fun s => (G s).rows)
    (fun s j => (((G s).rule j).pass a).toNat)

def all (G : ∀ s, Net (V s) (I s) (N s)) (s : S) :=
  (G s).rows.sum (Number.fin (N s))

theorem Rules.name (p : Rules src G) (k : Fin 4) :
    Family src (all G) (fun s j => ((G s).wires.id (((G s).row j).name k)).val) :=
  Column.sum (e := fun s => (G s).rows) (w := fun s => Number.fin (N s))
    p.rows _ (p.names k) p.entry

theorem Rules.pass (p : Rules src G) (a : Protect.Bits 4) :
    Family src (all G) (fun s j => (((G s).row j).pass a).toNat) :=
  Column.sum (e := fun s => (G s).rows) (w := fun s => Number.fin (N s))
    p.rows _ (p.accepts a) (constant _ 1)

end FccHP.Column
