module

public import FccHP.PhysicalProjection

/-! If a bounded test has exactly one selected index, sum its weighted indicators. No terminating search assumption is needed. -/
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


theorem locate (h : Value src n) (u : ∀ s, Fin (n s))
    (v : Rows src (fun s i => i = u s)) :
    Value src (fun s => (u s).val) := by
  refine (Unary.unarySum h (fun s i => if i = u s then i.val else 0) ?_).congr ?_
  · intro X r z q j b
    exact (v.get z q j b).out.choose b (constant _ 0)
  intro s
  simp

theorem smallest (f : Fin N → ℕ) (i : Fin N) :
    (List.finRange N).argmin f = some i ↔
      ∀ j, f i ≤ f j ∧ (f j ≤ f i → i.val ≤ j.val) := by
  simp [List.argmin_eq_some_iff,forall_and]

theorem argMin {f : ∀ s, Fin (n s) → ℕ} (a : Value src n) (b : Read src n f)
    (i : ∀ s, Fin (n s)) (e : ∀ s, (List.finRange (n s)).argmin (f s) = some (i s)) :
    Value src (fun s => (i s).val) := by
  refine locate a i ⟨?_⟩
  intro X r z q j v
  let H := fun x k => f (z x) (j x) ≤ f (z x) k ∧
    (f (z x) k ≤ f (z x) (j x) → (j x).val ≤ k.val)
  have d := b.atRow z q j v
  have u : Rows r H := by
    constructor
    intro Y t y l k w
    have a₁ := reindex d y l
    have a₂ := b.atRow (fun p => z (y p)) (GateTape.post q y l) k w
    exact (le a₁ a₂).and ((le a₂ a₁).implies (le (reindex v y l) w))
  refine (u.all (reindex a z q)).iff ?_
  intro x
  unfold H
  rw [← smallest,e,Option.some.injEq,eq_comm]
end FccHP.CorrectCost
