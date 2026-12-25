module

public import FccHP.WalkPowered

/-! Compute the reserved position, the destination and every comparison predicate of the designated-bit tests. -/
@[expose] public section
namespace FccHP.Motion
open Program Mix Normalize Power
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S : Type} {src : S → Data} {N : S → ℕ} {B : ∀ s, System (N s)}
variable {z : ∀ s, Copy (B s).tests (N s)} {d : S → Fin degree} {t n : ℕ}

variable {u : ∀ s, Marker (B s).tests (N s)}

theorem reserved (p : Graph src B) (v : Value src (fun s => (u s).1.val))
    (r : Value src (fun s => (u s).2.val)) :
    Value src (fun s => (Normalize.reserved (u s)).val) :=
  (p.tests.mul (constant src 2)).add (r.add (p.reps.mul v))

theorem side (p : Graph src B) (v : Value src (fun s => (u s).1.val))
    (q : Value src (fun s => (u s).2.val)) (e : Compare.Trial Tags t)
    (r : Report Tags Table.Symbol t × Report Tags Table.Symbol t) :
    Value src (fun s => (Compare.answer (motion (B s).src) (Normalize.reserved (u s)) e).1.val) ∧
    Code src Number.bit (fun s =>
      (Compare.checkGraph (B s).src Iterate.binary t).test (u s,e) r) := by
  have a := reserved (u := u) p v q
  have w := answer (z := fun s => Normalize.reserved (u s)) p a e
  refine ⟨w.1,?_⟩
  let f := fun b => if b = Compare.extract Iterate.binary r.1 then (1 : Table.Bit) else 0
  exact w.2.lookup (fun j s => (Number.bit.id
    (f ((B s).src.read (u s).1 (r.2 e.1 j)))).val)
    (fun j => (read (i := fun s => (u s).1) p v (r.2 e.1 j)).map Number.bit f)

end FccHP.Motion
