module

public import FccHP.CorrectCostWelch

/-! Solve the normalized Welch system on the given samples. Expose both coefficient vectors in their own numbering. -/
@[expose] public section
namespace FccHP.CorrectCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Protect ProbeCost
open Physical (Rows Holds holds every le)
variable {S X : Type} {src a b : S → Data} {i j k t n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

variable {e : S → ℕ} {y : ∀ s, Fin (prime (t s)) → F (t s)}
  {c : ∀ s, Answer (F (t s)) (t s) (e s)}

theorem first (h : Value src t) (b : Value src e) (p : Arr src y) :
    Arr src (fun s i =>
      Linear.solve (index (t s) (e s)) (equations (order (prime (t s))) (t s) (e s) (y s))
        (index (t s) (e s) i)) := by
  have d := (h.add b).add (b.add (constant _ 1))
  let f := fun s (i : Fin (prime (t s))) => equation (t s) (e s) (order (prime (t s)) i) (y s i)
  have m : Table src (fun s => index (t s) (e s)) (fun s => List.ofFn (f s)) := by
    refine ofFn (Unary.prime h) f ?_
    intro X w g u i v
    exact equationCost (reindex h g u) (reindex b g u)
      (Elem.order (t := fun x => t (g x)) i v) (p.get g u i v)
  exact (m.cons d (normalize h b)).solve d h

theorem pieces (h : Value src t) (b : Value src e)
    (p : Arr src (fun s i => c s (index (t s) (e s) i))) :
    Arr src (fun s => num (c s)) ∧ Arr src (fun s => den (c s)) := by
  constructor
  · constructor
    intro X w g u j v
    refine (p.get g u (fun x => finSumFinEquiv (.inl (j x))) v).congr ?_
    intro x
    simp [index,num]
  constructor
  intro X w g u j v
  refine (p.get g u (fun x => finSumFinEquiv (.inr (j x)))
    ((reindex (h.add b) g u).add v)).congr ?_
  intro x
  simp [index,den]
end FccHP.CorrectCost
