module

public import FccHP.WalkTrip

/-! Recover precisely the reverse word used in an endpoint report, and the reply to a designated-bit comparison. -/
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

theorem right (p : Graph src B) (v : Value src (fun s => (z s).val))
    {w : S → Path Tags (2*t)} (r : Code src (Number.path (2*t)) w) (a b : Fin t) :
    Code src (Number.path b.val) (fun s =>
      rightWord (motion (B s).src) (z s,w s) a b) := by
  let u := fun s => Power.port (motion (B s).src) (z s,w s) (stepAt a)
  have g := point (z := z) p v r (stepAt a).val
  have e := move (z := fun s => (u s).1) p g (r.map Number.tags (fun j => j (stepAt a)))
  have f := r.map (Number.path b.val)
    (fun j => Power.after ((),j) a b)
  exact (trip (z := fun s => (motion (B s).src (u s)).1) p e.1 f).2

theorem answer (p : Graph src B) (v : Value src (fun s => (z s).val)) (e : Compare.Trial Tags t) :
    Value src (fun s => (Compare.answer (motion (B s).src) (z s) e).1.val) ∧
    Code src (Number.path e.1.val)
      (fun s => (Compare.answer (motion (B s).src) (z s) e).2) :=
  trip (z := z) p v (Program.fixed src _ (Compare.cut e.1 e.2.1))

end FccHP.Motion
