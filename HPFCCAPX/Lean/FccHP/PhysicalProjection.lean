module

public import FccHP.PhysicalProtected

/-! Separate the Boolean assignment read from the packing and the error-correction algorithm. CorrectCost.correction and ProjectCost.projection supply the two algorithms. -/
@[expose] public section
namespace FccHP.Physical
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Seven Alphabet ProbeCost
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Test.Symbols

def countEdges (R : ℚ) (K u : ℕ) (z : Input) :=
  let B := ClauseCost.tests R K (Compare.target 16) z
  Graded.total (levelSize K u) (Test.sizesAt (fun i => (B i).tests) (2*4))

def stream (R : ℚ) (K u : ℕ) (z : Input) (w : Selection (countEdges R K u z)) (i : Fin K) :=
  let B := ClauseCost.tests R K (Compare.target 16) z
  Protect.view (B i).inputs (solutions (fun j => (B j).codec) (fun j => (B j).checks)
    (levelSize K u) w i)

def Projection (R : ℚ) (K u : ℕ) : Prop :=
  ∀ {S : Type} {src : S → Data} (z : S → Input), Output src (fun s => (z s).pack) →
    ∀ w : ∀ s, Selection (countEdges R K u (z s)), Packing src w →
    ∀ i, Output src (fun s => List.ofFn (stream R K u (z s) (w s) i))

theorem readback (v : 1 < R) {u : ℕ} (p : Projection R K u) (c : Correction) : Readback R K u := by
  intro S src z a x b i
  let w := fun s => result R K u (z s) (x s)
  have k := p z a w (actual v K u (z := z) a b) i
  exact verify (z := z) (y := fun s => stream R K u (z s) (w s) i) v i.val a c k

open Threshold

theorem realize (A : Source.Algorithm P) (v : 1 < R) (c : Correction)
    (p : R < A.b → Projection R (count A.b (level A.b A.lower R)) (level A.b A.lower R)) :
    Nonempty (Stream.Realization A v) :=
  ProbeCost.realize A v (fun h => readback v (p h) c)
end FccHP.Physical
