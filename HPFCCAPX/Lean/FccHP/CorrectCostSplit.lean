module

public import FccHP.CorrectCostBuild

/-! Split a coefficient vector in the exact numerator-then-denominator order used by the first system. -/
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


open Iterate (Number)
variable {u : ∀ s, Fin (n s) → F (t s)}

theorem Arr.raw (p : Arr src u) : Read src n (fun s j => (u s j).val) :=
  row _ fun g q j v => (p.get g q j v).val

theorem combine (a : Value src n) (f : ∀ s, Fin (n s) ⊕ Fin (m s) → F (t s))
    (l : Arr src (fun s i => f s (.inl i))) (r : Arr src (fun s i => f s (.inr i))) :
    Arr src (fun s i => f s (finSumFinEquiv.symm i)) := by
  have h := Column.sum (e := fun s => Number.fin (n s)) (w := fun s => Number.fin (m s))
    a (fun s i => (f s i).val) l.raw r.raw
  constructor
  intro X w g b i v
  have d := Column.Read.atRow h g b i v
  refine d.congr ?_
  intro x
  change (f (g x) (Sum.map id id (finSumFinEquiv.symm (i x)))).val = (f (g x) (finSumFinEquiv.symm (i x))).val
  cases finSumFinEquiv.symm (i x) <;> rfl

theorem neg (a : Value src t) (p : Arr src u) :
    Arr src (fun s i => -(u s i)) := by
  constructor
  intro X w g b i v
  exact ((zero w _).sub (p.get g b i v) (reindex a g b)).congr (fun _ => zero_sub _)
end FccHP.CorrectCost
