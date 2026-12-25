module

public import FccHP.IndexedTest

/-! Decode the powered family with its otherwise unused trailing repetition index. -/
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

theorem main (p : Graph src B) (e : ∀ s, Main (B s).tests (N s) t)
    (a : Program.Index src (fun s => first (B s).tests (N s) t) e) (k : Request t) :
    Value src (fun s => feature (B s) (.inl (e s)) k) := by
  let u := fun s => Number.fin (Normalize.count (B s).tests (N s))
  let v := Number.path (2*t)
  let j := Number.fin (2*t-1)
  have x := Program.unpair (fun s => ((u s).prod v).prod j) (fun _ => Number.fin t)
    e (constant src t) a
  have y := Program.unpair (fun s => (u s).prod v) (fun _ => j)
    (fun s => (e s).1) (constant src j.size) x.1
  have z := Program.unpair u (fun _ => v)
    (fun s => (e s).1.1) (constant src v.size) y.1
  let g := fun s => (e s).1.1.1
  have l : Code src (Number.fin t) (fun s => (e s).2) := x.2
  have b : Code src j (fun s => (e s).1.2) := y.2
  have c : Code src v (fun s => (e s).1.1.2) := z.2
  refine l.lookup (fun i s => feature (B s) (.inl ((e s).1,i)) k) ?_
  intro i
  refine b.lookup (fun r s => feature (B s) (.inl (((e s).1.1,r),i)) k) ?_
  intro r
  exact c.lookup (fun w s => feature (B s) (.inl (((g s,w),r),i)) k)
    (fun w => fixedMain (z := g) p z.1 w r i k)

end FccHP.Indexed
