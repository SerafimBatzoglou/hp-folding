module

public import FccHP.IndexedMain

/-! Decode the designated address and the variable-radix copy position. Preserve the trial length field in its numbering. -/
@[expose] public section
namespace FccHP.Indexed
open Program Motion Mix Normalize Power Compare
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S : Type} {src : S → Data} {N : S → ℕ} {B : ∀ s, System (N s)}
variable {z : ∀ s, Copy (B s).tests (N s)} {d : S → Fin degree} {t n : ℕ}

theorem fixedSide (p : Graph src B) (u : ∀ s, Marker (B s).tests (N s))
    (v : Value src (fun s => (u s).1.val)) (q : Value src (fun s => (u s).2.val))
    (e : Trial Tags t) (k : Request t) :
    Value src (fun s => feature (B s) (.inr (u s,e)) k) := by
  rcases k with (_|_)|r
  · exact p.count.add v
  · exact (Motion.answer (z := fun s => Normalize.reserved (u s)) p
      (Motion.reserved (u := u) p v q) e).1
  exact (Motion.side (u := u) p v q e r).2

theorem side (p : Graph src B) (e : ∀ s, Side (B s).tests (N s) t)
    (a : Program.Index src (fun s => second (B s).tests (N s) t) e) (k : Request t) :
    Value src (fun s => feature (B s) (.inr (e s)) k) := by
  let u := fun s => Number.fin (N s)
  let v := fun s => Number.fin (Normalize.reps (B s).tests (N s))
  have x := Program.unpair (fun s => (u s).prod (v s)) (fun _ => trial t)
    e (constant src (trial t).size) a
  have y := Program.unpair u v (fun s => (e s).1) p.reps x.1
  have z : Code src (trial t) (fun s => (e s).2) := x.2
  exact z.lookup (fun j s => feature (B s) (.inr ((e s).1,j)) k)
    (fun j => fixedSide p (fun s => (e s).1) y.1 y.2 j k)

theorem test (p : Graph src B) (e : ∀ s, Tests (B s).tests (N s) t)
    (a : Program.Index src (fun s => Number.tests (B s).tests (N s) t) e) (k : Request t) :
    Value src (fun s => feature (B s) (e s) k) := by
  refine Program.cases (fun s => first (B s).tests (N s) t)
    (fun s => second (B s).tests (N s) t) e (mainSize p t) a
    (fun s i => feature (B s) i k) ?_ ?_
  · intro X g x h
    exact main (B := fun i => B (g i)) (p.raw.pre g) x h k
  intro X g x h
  exact side (B := fun i => B (g i)) (p.raw.pre g) x h k

end FccHP.Indexed
