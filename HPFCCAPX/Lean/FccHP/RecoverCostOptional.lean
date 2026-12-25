module

public import FccHP.RecoverCostSelect

/-! Return the incumbent when the decoder emits no candidate. Both tape branches are polynomial on their whole input domains. -/
@[expose] public section
namespace FccHP.RecoverCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex)
variable {S X : Type} {src a b : S → Data} {i j k n : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Protect Threshold
variable {z : S → Format.Source} {x : ∀ s, Bits (z s).val.t}

theorem select {v : ∀ s, Option (Bits (z s).val.t)}
    (h : Output src (fun s => (z s).val.pack))
    (a : Output src (fun s => List.ofFn (x s))) (b : Output src (fun s => data (v s))) :
    Output src (fun s => List.ofFn ((problem (z s)).select (x s) (v s))) := by
  let H := fun s => (v s).isSome = true
  refine branch (H := H) (present b) ?_ ?_
  · let g := fun t : Subtype H => t.val
    let y := fun t : Subtype H => (v (g t)).get t.property
    have e (t : Subtype H) : v (g t) = some (y t) :=
      (Option.some_get t.property).symm
    have u := input (fun t => src (g t))
    have w : Output (fun t => src (g t)) (fun t => List.ofFn (y t)) := by
      refine ((GateTape.post b g u).drop (constant _ 1)).congr ?_
      intro t
      rw [e]
      rfl
    have m := GateTape.objective (fun t => (z (g t)).val) (GateTape.post h g u)
    refine (better (z := fun t => z (g t)) (x := fun t => x (g t)) (y := y)
      m (GateTape.post a g u) w).congr ?_
    intro t
    rw [← e]
  · let g := fun t : {s // ¬H s} => t.val
    refine (GateTape.post a g (input (fun t => src (g t)))).congr ?_
    intro t
    have e : v t.val = none := Option.not_isSome_iff_eq_none.mp t.property
    rw [e]
    rfl
end FccHP.RecoverCost
