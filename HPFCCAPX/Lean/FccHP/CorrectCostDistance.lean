module

public import FccHP.CorrectCostUnique

/-! The exact inner Hamming distance is a column sum of unequal bits. Both the block number and candidate symbol may vary. -/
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

theorem blockBit (h : Value src t) (a : Output src (fun s => List.ofFn (r s)))
    (u : Value src (fun s => (z s).val)) (v : Value src (fun s => (y s).val)) :
    Value src (fun s => (block (r s) (z s) (y s)).toNat) :=
  (GateTape.atBit a (v.add ((Unary.radix h).mul u))).congr fun s =>
    Scan.read_cell (r s) (finProdFinEquiv (z s,y s))

theorem distance (h : Value src t) (a : Output src (fun s => List.ofFn (r s)))
    (u : Value src (fun s => (z s).val)) (v : Value src (fun s => (y s).val)) :
    Value src (fun s => hammingDist (inner (y s)) (block (r s) (z s))) := by
  have q := Unary.radix h
  let F := fun s j => if inner (y s) j ≠ block (r s) (z s) j then 1 else 0
  refine (Unary.unarySum q F ?_).congr (fun _ => (distance_sum _ _).symm)
  intro X w g b j d
  have m := Unary.dotCost (reindex (Unary.width h) g b) (reindex q g b)
    (fun _ => le_rfl) (reindex v g b) d
  have e := blockBit (r := fun x => r (g x)) (z := fun x => z (g x)) (y := j)
    (reindex h g b) (GateTape.post a g b) (reindex u g b) d
  refine ((m.eq e).choose (constant _ 0) (constant _ 1)).congr ?_
  intro x
  rw [Unary.dot_eq (y (g x)) (j x)]
  unfold F
  cases inner (y (g x)) (j x) <;> cases block (r (g x)) (z (g x)) (j x) <;> rfl
end FccHP.CorrectCost
