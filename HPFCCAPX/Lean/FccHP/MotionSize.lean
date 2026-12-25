module

public import FccHP.ProgramFinite

/-! The graph and an input copy are the only variable-size data needed to follow any fixed tag. -/
@[expose] public section
namespace FccHP.Motion
open Program Mix Normalize
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S : Type} {src : S → Data} {N : S → ℕ} {B : ∀ s, System (N s)}
variable {z : ∀ s, Copy (B s).tests (N s)} {d : S → Fin degree}

def Graph (src : S → Data) (B : ∀ s, System (N s)) :=
  Output src (fun s => GraphTape.encode (B s))

theorem Graph.raw (p : Graph src B) : Output src (fun s => GraphTape.encode (B s)) := p

theorem Graph.arity (p : Graph src B) : Value src N :=
  (p.raw.field 0).congr (fun s => (Access.dimensions (B s)).1)

theorem Graph.tests (p : Graph src B) : Value src (fun s => (B s).tests) :=
  (p.raw.field 2).congr (fun s => (Access.dimensions (B s)).2.2)

theorem Graph.reps (p : Graph src B) :
    Value src (fun s => Normalize.reps (B s).tests (N s)) :=
  (p.tests.div p.arity).add (constant src 1)

theorem Graph.count (p : Graph src B) :
    Value src (fun s => Normalize.count (B s).tests (N s)) :=
  (p.tests.mul (constant src 2)).add (p.arity.mul p.reps)

def LowCost (src : S → Data) (B : ∀ s, System (N s))
    (y : ∀ s, Low (B s).tests (N s)) :=
  Value src (fun s => (y s).1.val) ∧ Value src (fun s => (y s).2.val)

theorem equality (p : Graph src B) (v : Value src (fun s => (z s).val))
    (r : Value src (fun s => (d s).val)) (b : Bool) :
    LowCost src B (fun s => Rotation.orient b (Normalize.equality (B s).src) (z s,d s)) := by
  have a := (v.endpoint r).pair p.raw (Rotation.equality_machine b)
  exact (a.congr fun s => Rotation.equality_exact b (B s) (z s,d s)).fields

end FccHP.Motion
