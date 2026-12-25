module

public import FccHP.CorrectCostSecond

/-! The exact protected witness decoder runs in polynomial time on every received word, with no promise about its distance from the code. -/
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

theorem recover (h : Value src t) (a : Output src (fun s => List.ofFn (r s))) :
    Output src (fun s => List.ofFn (receive (t s) (r s))) := by
  have y : Arr src (fun s => unpack (fit (t s)) (Protect.read (r s))) := by
    constructor
    intro X w g u i v
    exact sample (r := fun x => r (g x)) (reindex h g u) (GateTape.post a g u) i v
  have b := correctCost h ((Unary.radix h).div (constant src 8)) y
  refine PolyCost.write (f := fun s => receive (t s) (r s)) h (row _ ?_)
  intro X w g u i v
  have d := ((b.get g u i v).eq (zero _ _)).not
  refine d.out.congr ?_
  intro x
  rw [receive_eq]
  simp [flag,Bool.toNat]

theorem correction : Physical.Correction := by
  intro S src t h r a
  exact recover (r := r) h a

open Threshold

theorem realize (A : Source.Algorithm P) (v : 1 < R)
    (p : R < A.b → Physical.Projection R (count A.b (level A.b A.lower R)) (level A.b A.lower R)) :
    Nonempty (Stream.Realization A v) :=
  Physical.realize A v correction p
end FccHP.CorrectCost
