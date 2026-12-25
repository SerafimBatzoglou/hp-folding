module

public import FccHP.ColumnAccess

/-! Assemble a column indexed by a disjoint sum. Restrict to the two families in their original order. -/
@[expose] public section
namespace FccHP.Column
open Port (endpoint Fast)
open Program GraphTape NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {n v N : S → ℕ} {d t : ℕ}

variable {I J : S → Type} {e : ∀ s, Number (I s)} {w : ∀ s, Number (J s)}

theorem reindex (p : Value src n) {r : X → Data} (g : X → S)
    (u : Output r (fun x => src (g x))) : Value r (fun x => n (g x)) := by
  obtain ⟨f,h,k⟩ := p
  exact (u.apply h).congr fun x => k (g x)

theorem sum (h : Value src (fun s => (e s).size)) (f : ∀ s, I s ⊕ J s → ℕ)
    (p : Family src e (fun s j => f s (.inl j)))
    (q : Family src w (fun s j => f s (.inr j))) :
    Family src (fun s => (e s).sum (w s)) f := by
  apply family
  intro X r g u j v
  refine Program.cases (fun x => e (g x)) (fun x => w (g x)) j
    (reindex h g u) v (fun x => f (g x)) ?_ ?_
  · intro Y z a b
    exact p.atRow (g ∘ z) (u.pre z) a b
  intro Y z a b
  exact q.atRow (g ∘ z) (u.pre z) a b

end FccHP.Column
