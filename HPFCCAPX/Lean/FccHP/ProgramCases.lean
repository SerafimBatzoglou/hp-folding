module

public import FccHP.ProgramSum

/-! Deduce the cost of a dependent case split by proving one uniform statement for all members of each family. -/
@[expose] public section
namespace FccHP.Program
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

variable {U V : S → Type} (u : ∀ s, Number (U s)) (v : ∀ s, Number (V s))
  (y : ∀ s, U s ⊕ V s)

theorem cases (r : Value src (fun s => (u s).size))
    (p : Index src (fun s => (u s).sum (v s)) y)
    (f : ∀ s, U s ⊕ V s → ℕ)
    (a : ∀ {X : Type} (g : X → S) (x : ∀ t, U (g t)),
      Index (fun t => src (g t)) (fun t => u (g t)) x →
      Value (fun t => src (g t)) (fun t => f (g t) (.inl (x t))))
    (b : ∀ {X : Type} (g : X → S) (x : ∀ t, V (g t)),
      Index (fun t => src (g t)) (fun t => v (g t)) x →
      Value (fun t => src (g t)) (fun t => f (g t) (.inr (x t)))) :
    Value src (fun s => f s (y s)) := by
  apply casesOf u v y r p
  · let g := fun x : Left y => x.val.1
    have h := a g (fun x => x.val.2)
    refine (h ?_).congr (fun x => congrArg (f (g x)) x.property.symm)
    unfold Index at p
    exact (p.pre g).congr fun x => by rw [show y (g x) = _ from x.property]; rfl
  let g := fun x : Right y => x.val.1
  have h := b g (fun x => x.val.2)
  refine (h ?_).congr (fun x => congrArg (f (g x)) x.property.symm)
  unfold Index at p
  refine ((p.pre g).sub (r.pre g)).congr ?_
  intro x
  rw [show y (g x) = _ from x.property]
  exact Nat.add_sub_cancel_left _ _

end FccHP.Program
