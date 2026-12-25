module

public import FccHP.RepeatCostSizes

/-! A fixed outer sum over levels and two input-sized bounded scans find the unique requested endpoint in the entire repeated graph. -/
@[expose] public section
namespace FccHP.RepeatCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Tripartite Graded
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {g t : S → Fin K → ℕ} {H : ∀ s i, Tripartite (Fin (t s i)) (g s i)}

open TorusCost (endpointAt Plan)

variable (r : ℕ) (p : ∀ i, Plan src (fun s => H s i))

include p in
theorem atCopy (d : Torus.Side) (b : Bool) (i : Fin K) (q : Value src k) :
    Value src (fun s => ∑ j : Fin (copies r (g s) i), ∑ x : Fin (g s i),
      flag (rank (copies r (g s)) (g s) i j.val x.val = k s) *
        rank (copies r (g s)) (t s) i j.val (endpointAt (H s i) d b x).val) := by
  have a : Array src g := fun i => (p i).count
  have w : Array src t := fun i => (p i).names
  apply Unary.unarySum (copiesCost r a i)
  intro X u h v j e
  apply Unary.unarySum (reindex (a i) h v)
  intro Y z l f x c
  have y := GateTape.post v l f
  let o := h ∘ l
  have jv := reindex e l f
  have em := reindex (offsetCost r a a i) o y
  have vm := reindex (offsetCost r a w i) o y
  have u := em.add ((jv.mul (reindex (a i) o y)).add c)
  have a' := ((p i).endpt d b).atRow o y x c
  have v' := vm.add ((jv.mul (reindex (w i) o y)).add a')
  exact (u.eq (reindex q o y)).mul v'

include p in
theorem entry (d : Torus.Side) (b : Bool)
    (e : ∀ s, Fin (total r (g s))) (q : Value src (fun s => (e s).val)) :
    Value src (fun s => (endpointAt (repeated r (H s)) d b (e s)).val) := by
  exact (Program.sum _ (fun i => atCopy r p d b i q)).congr
    fun s => scan r (g s) (t s) (H s) d b (e s)

end FccHP.RepeatCost
