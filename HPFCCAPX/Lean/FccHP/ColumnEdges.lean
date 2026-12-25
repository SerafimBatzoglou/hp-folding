module

public import FccHP.ColumnRules

/-! Translate one Boolean row into its four graph edges. The private tuple vertex follows all wire vertices. -/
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

abbrev Edge (_G : ∀ s, Net (V s) (I s) (N s)) (s : S) :=
  Verifier.Net.Id (I s) (N s) × Fin 4

theorem edge (f : ∀ s, Edge G s → ℕ)
    (h : ∀ k, Family src (all G) (fun s j => f s (j,k))) :
    Family src (fun s => (G s).edges) f := by
  apply family
  intro X r g u j v
  obtain ⟨a,b⟩ := Program.unpair (fun x => all G (g x)) (fun _ => Number.fin 4)
    j (constant _ 4) v
  have p : Code r (Number.fin 4) (fun x => (j x).2) := b
  exact p.lookup (fun k x => f (g x) ((j x).1,k))
    (fun k => (h k).atRow g u (fun x => (j x).1) a)

theorem Rules.left (p : Rules src G) :
    Family src (fun s => (G s).edges)
      (fun s j => ((G s).verts.id ((G s).graph.left j)).val) :=
  edge (G := G) _ p.name

theorem Rules.right (p : Rules src G) :
    Family src (fun s => (G s).edges)
      (fun s j => ((G s).verts.id ((G s).graph.right j)).val) := by
  apply edge (G := G)
  intro k
  apply family
  intro X r g u j v
  exact (reindex p.wires g u).add v

theorem Rules.test (p : Rules src G) (x : Table.Symbol × Table.Symbol) :
    Family src (fun s => (G s).edges)
      (fun s j => (Number.bit.id ((G s).graph.test j x)).val) := by
  apply edge (G := G)
  intro k
  apply family
  intro X r g u j v
  have a := (p.pass (Iterate.booleans 4 x.2)).atRow g u j v
  have b : Code r Number.bool
      (fun y => ((G (g y)).row (j y)).pass (Iterate.booleans 4 x.2)) := by
    refine a.congr ?_
    intro y
    dsimp only
    cases ((G (g y)).row (j y)).pass (Iterate.booleans 4 x.2) <;> rfl
  exact b.map Number.bit (fun z => if x.1 0 = x.2 k ∧ z = true then 1 else 0)

end FccHP.Column
