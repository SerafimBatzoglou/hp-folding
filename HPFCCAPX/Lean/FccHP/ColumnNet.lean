module

public import FccHP.ColumnEdges

/-! Compose the four-place rule interface with the exact graph writer and the full polynomial-time amplifier. -/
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

theorem Rules.plan (p : Rules src G) : Plan src (fun s => (G s).system) :=
  ⟨p.inputs,p.wires.add (p.rows.add p.inputs),(p.rows.add p.inputs).mul (constant _ 4),
    p.left,p.right,p.test,p.entry,fun x => constant _ (Number.bit.id (x 0)).val⟩

theorem Rules.write (p : Rules src G) :
    Output src (fun s => encode (G s).system) := p.plan.write

theorem Rules.amplify (p : Rules src G) (h : ∀ s, 0 < N s) (pos : 0 < t) :
    Output src (fun s => encode ((G s).system.amplified t)) :=
  p.plan.amplify pos h (fun s => (G s).enough)

theorem circuit {l m : S → ℕ} (C : ∀ s, Circuit (l s) (m s))
    (p : Rules src (fun s => Verifier.network (C s))) (pos : 0 < t) :
    Output src (fun s => encode ((C s).tests t)) :=
  p.amplify (fun s => Protect.length_pos (l s)) pos

end FccHP.Column
