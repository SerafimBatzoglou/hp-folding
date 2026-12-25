module

public import FccHP.CorrectCostDistance

/-! Recover the nearest Hadamard word, respecting the original first-minimum tie convention, and reduce its label modulo the selected prime. -/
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

variable {r : ∀ s, Bits (length (t s))}
  {z y : ∀ s, Symbol (width (t s))}

theorem found (b : ℕ) (x : Bits (2^b)) :
    (List.finRange (2^b)).argmin (fun j => hammingDist (inner j) x) = some (nearest b x) := by
  unfold nearest
  cases e : (List.finRange (2^b)).argmin (fun j => hammingDist (inner j) x) with
  | none =>
    have h := List.mem_finRange (0 : Fin (2^b))
    rw [List.argmin_eq_none.mp e] at h
    contradiction
  | some => rfl

theorem nearestCost (h : Value src t) (a : Output src (fun s => List.ofFn (r s)))
    (u : Value src (fun s => (z s).val)) :
    Value src (fun s => (read (r s) (z s)).val) := by
  let f := fun s y => hammingDist (inner y) (block (r s) (z s))
  refine argMin (f := f) (Unary.radix h) ?_ _ (fun _ => found _ _)
  refine row _ ?_
  intro X w g b j d
  exact distance (r := fun x => r (g x)) (z := fun x => z (g x)) (y := j)
    (reindex h g b) (GateTape.post a g b) (reindex u g b) d

theorem sample (h : Value src t) (a : Output src (fun s => List.ofFn (r s)))
    (i : ∀ s, Fin (prime (t s))) (b : Value src (fun s => (i s).val)) :
    Value src (fun s => (unpack (fit (t s)) (read (r s)) (i s)).val) := by
  refine ((nearestCost (r := r) (z := fun s => Fin.castLE (fit (t s)) (i s)) h a b).mod
    (Unary.prime h)).congr ?_
  intro s
  rw [unpack,Unary.value]
  rfl
end FccHP.CorrectCost
