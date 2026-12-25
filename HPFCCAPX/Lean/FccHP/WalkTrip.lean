module

public import FccHP.MotionMove

/-! Trace a fixed-length port word. Both the final copy and the full reversed word of returned tags are computed in polynomial time. -/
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

theorem join {X Y Z : Type} {m : Number X} {r : Number Y} {x : S → X} {y : S → Y}
    (p : Code src m x) (q : Code src r y) (a : Number Z) (f : X → Y → Z) :
    Code src a (fun s => f (x s) (y s)) :=
  p.lookup (fun i s => (a.id (f i (y s))).val) (fun i => q.map a (f i))

theorem trip (p : Graph src B) (v : Value src (fun s => (z s).val))
    {w : S → Path Tags n} (r : Code src (Number.path n) w) :
    Value src (fun s => (Power.trip (motion (B s).src) n (z s,w s)).1.val) ∧
    Code src (Number.path n) (fun s => (Power.trip (motion (B s).src) n (z s,w s)).2) := by
  induction n generalizing z with
  | zero => exact ⟨v,r⟩
  | succ n ih =>
    let u := fun s => motion (B s).src (z s,w s 0)
    have a := move (z := z) p v (r.map Number.tags (fun j => j 0))
    have b := ih (z := fun s => (u s).1) a.1
      (r.map (Number.path n) (fun j i => j i.succ))
    exact ⟨b.1,join b.2 a.2 (Number.path (n+1)) (fun f j => Fin.snoc f j)⟩

theorem point (p : Graph src B) (v : Value src (fun s => (z s).val))
    {w : S → Path Tags n} (r : Code src (Number.path n) w) (j : ℕ) :
    Value src (fun s => (Power.point (motion (B s).src) (z s,w s) j).val) := by
  induction j with
  | zero => exact v
  | succ j ih =>
    by_cases e : j < n
    · simp only [Power.point,dite_eq_left e]
      exact (move (z := fun s => Power.point (motion (B s).src) (z s,w s) j)
        p ih (r.map Number.tags (fun f => f ⟨j,e⟩))).1
    simp only [Power.point,dite_eq_right e]
    exact ih

end FccHP.Motion
