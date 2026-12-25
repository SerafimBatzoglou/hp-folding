module

public import FccHP.CorrectCostFirst

/-! Generate and solve the quotient system in coefficient order. Evaluation and the second solve include all field points. -/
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

theorem eval {z : ∀ s, F (t s)} {f : ∀ s, Fin (n s) → F (t s)}
    (h : Value src t) (a : Value src n) (p : Arr src f) (q : Elem src z) :
    Elem src (fun s => value (f s) (z s)) := by
  have m : Arr src (fun s i => z s ^ i.val * f s i) := by
    constructor
    intro X w g u j v
    have b := reindex h g u
    exact ((q.pull g u).pow b v).mul (p.get g u j v) b
  exact m.sum a h

theorem second (h : Value src t) (b : Value src e)
    (p : Arr src (fun s i => c s (index (t s) (e s) i))) :
    Arr src (fun s => Linear.solve (Equiv.refl _)
      (quotient_system (order (prime (t s))) (c s))) := by
  obtain ⟨f,d⟩ := pieces (c := c) h b p
  let rows := fun s i => quotient_row (c s) (order (prime (t s)) i)
  have a : Table src (fun s => Equiv.refl (Fin (t s))) (fun s => List.ofFn (rows s)) := by
    refine ofFn (Unary.prime h) rows ?_
    intro X w g u i v
    have z := Elem.order (t := fun x => t (g x)) i v
    have y := reindex h g u
    have k := eval y (reindex (b.add (constant _ 1)) g u) (d.pull g u) z
    refine ⟨eval y (reindex (h.add b) g u) (f.pull g u) z,⟨?_⟩⟩
    intro Y r l q j t'
    have d' := reindex y l q
    exact (k.pull l q).mul ((z.pull l q).pow d' t') d'
  exact a.solve h h

theorem correctCost (h : Value src t) (b : Value src e) (p : Arr src y) :
    Arr src (fun s => correct (order (prime (t s))) (t s) (e s) (y s)) :=
  second (c := fun s => Linear.solve (index (t s) (e s))
    (equations (order (prime (t s))) (t s) (e s) (y s))) h b (first h b p)
end FccHP.CorrectCost
