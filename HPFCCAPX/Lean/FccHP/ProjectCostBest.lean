module

public import FccHP.ProjectCostFailures

/-! Compile the original left fold over the copies, starting with the all-false assignment and keeping the earlier value on a tie. -/
@[expose] public section
namespace FccHP.ProjectCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Physical (Rows Holds holds every existsFin allCells someCell le Cell)
open ProbeCost (row tally)
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Clause
variable {l v : S → ℕ} {F : ∀ s, Formula (v s) (l s)}
  {w : ∀ s, Selection (Torus.count (6*l s) (21*l s))}
  {y : ∀ s, Assignment (v s)}

theorem betterCost {u : ∀ s, Assignment (v s)} (a : ClauseCost.Plan src F)
    (p : Bits src y) (q : Bits src u) :
    Bits src (fun s => better (F s) (y s) (u s)) := by
  have b := le (failureCount a p) (failureCount a q)
  refine (RecoverCost.choose b.out p q).congr ?_
  intro s
  dsimp only [better]
  split <;> rfl

def best (F : Formula M N) (u : Fin K → Assignment M) (j : ℕ) :=
  ((List.ofFn u).take j).foldl (better F) (fun _ => false)

theorem step (F : Formula M N) (u : Fin K → Assignment M) (j : Fin K) :
    best F u (j.val+1) = better F (best F u j.val) (u j) := by
  have h : j.val < (List.ofFn u).length := by simp
  rw [best,List.take_succ_eq_append_getElem h,List.foldl_append,List.foldl_cons,List.foldl_nil,List.getElem_ofFn]
  rfl

theorem pickCost (a : ClauseCost.Plan src F) (b : Value src n)
    (u : ∀ s, Fin (n s) → Assignment (v s))
    (c : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun x => src (g x)) →
      ∀ i : ∀ x, Fin (n (g x)), Value r (fun x => (i x).val) →
      Bits r (fun x => u (g x) (i x))) :
    Bits src (fun s => pick (F s) (u s)) := by
  let f := fun s j => best (F s) (u s) j
  have e : Output src (fun s => List.ofFn (f s (n s))) := by
    refine Stages.run b a.vars (fun s j => List.ofFn (f s j)) ?_ (fun _ _ _ => List.length_ofFn.le) ?_
    · exact PolyCost.write (f := fun s (_ : Fin (v s)) => false) a.vars (constant _ 0)
    intro X r g q i d z
    have w := betterCost (y := fun x => f (g x) (i x).val) (a.pull g q) z (c g q i d)
    exact Output.congr w fun _ => congrArg List.ofFn (step _ _ _).symm
  exact e.congr fun _ => by simp [f,best,pick,List.take_of_length_le]
end FccHP.ProjectCost
