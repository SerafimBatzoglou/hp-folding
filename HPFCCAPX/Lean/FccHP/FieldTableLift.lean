module

public import FccHP.FieldTableCoordinates

/-! The relation X² = 1 + mark X turns a quadratic field operation into a fixed number of lookups at the preceding level. -/
@[expose] public section
namespace FccHP.FieldTable
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Tower QuadraticAlgebra
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {L : ∀ s, Level (k s)}

theorem Ops.next (p : Ops src L) : Ops src (fun s => (L s).next) := by
  refine ⟨(p.card.mul p.card).congr (fun s => (card_step _).symm),?_,?_,?_,?_⟩
  · exact pack p (z := fun _ => 0) p.zero p.zero
  · exact pack p (z := fun _ => 1) p.one p.zero
  · exact pack p (z := fun s => generator (L s).mark) p.zero p.one
  intro X a g u b x y v w
  have q := p.pull g u
  obtain ⟨A,B⟩ := split q (z := x) v
  obtain ⟨C,D⟩ := split q (z := y) w
  cases b
  · exact pack q (z := fun s => x s+y s) (q.add A C) (q.add B D)
  exact pack q (z := fun s => x s*y s)
    (q.add (q.mul A C) (q.mul (q.mul q.one B) D))
    (q.add (q.add (q.mul A D) (q.mul B C)) (q.mul (q.mul q.mark B) D))

end FccHP.FieldTable
