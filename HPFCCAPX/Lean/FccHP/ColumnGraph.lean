module

public import FccHP.ColumnWrite

/-! The five indexed graph columns and three dimensions are a sufficient source interface for the full amplifier. -/
@[expose] public section
namespace FccHP.Column
open Port (endpoint Fast)
open Program GraphTape NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {n v N : S → ℕ} {d t : ℕ}

structure Plan (src : S → Data) (B : ∀ s, System (N s)) : Prop where
  inputs : Value src N
  vars : Value src (fun s => (B s).vars)
  tests : Value src (fun s => (B s).tests)
  left : Read src (fun s => (B s).tests) (fun s i => ((B s).src.graph.left i).val)
  right : Read src (fun s => (B s).tests) (fun s i => ((B s).src.graph.right i).val)
  test : ∀ x, Read src (fun s => (B s).tests)
    (fun s i => (Number.bit.id ((B s).src.graph.test i x)).val)
  entry : Read src N (fun s i => ((B s).src.atInput i).val)
  observe : ∀ x, Read src N (fun s i => (Number.bit.id ((B s).src.read i x)).val)

variable {B : ∀ s, System (N s)}

theorem Plan.write (p : Plan src B) : Output src (fun s => encode (B s)) := by
  have l := array p.tests (fun s => (B s).src.graph.left) p.left
  have r := array p.tests (fun s => (B s).src.graph.right) p.right
  have a := matrix p.tests (fun s => (fields (B s)).2.2.1)
    (fun j => p.test (Materialize.pairs.id.symm j))
  have e := array p.inputs (fun s => (B s).src.atInput) p.entry
  have w := matrix p.inputs (fun s => (fields (B s)).2.2.2.2)
    (fun j => p.observe (Number.symbol.id.symm j))
  have u := l.append (r.append (a.append (e.append w)))
  exact p.inputs.word.append (p.vars.word.append (p.tests.word.append u))

theorem Plan.amplify (p : Plan src B) (pos : 0 < t)
    (h : ∀ s, 0 < N s) (e : ∀ s, N s ≤ (B s).tests) :
    Output src (fun s => encode ((B s).amplified t)) := by
  obtain ⟨f,g,z⟩ := Limit.total pos
  exact (p.write.apply g).congr fun s => z ⟨N s,B s,h s,e s⟩

end FccHP.Column
