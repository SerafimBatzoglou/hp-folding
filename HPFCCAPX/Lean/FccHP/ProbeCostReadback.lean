module

public import FccHP.ProbeCostPoints

/-! Reduce the remaining decoder cost to the actual family of candidate witnesses at the requested precision from the circuit tape and site queries. -/
@[expose] public section
namespace FccHP.ProbeCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Seven Alphabet
variable {S X : Type} {src a b : S → Data} {i j k n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {P : Source.Problem} {A : Source.Algorithm P}

open Threshold RecoverCost
variable {b₀ : ℕ} {h : 2 ≤ b₀} {v : 1 < R}

def family (R : ℚ) (K : ℕ) (z : Input) (j : Fin K) :=
  CompareCost.query R j.val z

def extracted (R : ℚ) (K u : ℕ) (z : Input) (x : ℕ → Site) :=
  let L := Compare.target 16
  let C := family R K z
  (Verifier.assemble C L u (fun i => (C i).tests L)).2 x

def Readback (R : ℚ) (K u : ℕ) : Prop :=
  ∀ {S : Type} {src : S → Data} (z : S → Input), Output src (fun s => (z s).pack) →
    ∀ x : S → ℕ → Site, Path src x →
    ∀ i, Output src (fun s => data (extracted R K u (z s) (x s) i))

theorem same (z : Format.Source) (x : ℕ → Site) :
    answers h v z x =
      extracted R (count b₀ (level b₀ h R)) (level b₀ h R) z.val x := by
  unfold answers
  dsimp only
  rw [Verifier.compile_eq]
  rfl

theorem cost (c : Readback R (count b₀ (level b₀ h R)) (level b₀ h R)) :
    Candidates h v := by
  intro S src z a b f d i
  have t : Path src (fun s => StepCode.points (StepCode.parse ((z s).target h v) (f s))) :=
    path (w := fun s => (z s).target h v) (f := f) b d
  refine (c (fun s => (z s).val) a _ t i).congr ?_
  intro s
  rw [same]

theorem realize (A : Source.Algorithm P) (v : 1 < R)
    (a : R < A.b → Readback R (count A.b (level A.b A.lower R)) (level A.b A.lower R)) :
    Nonempty (Stream.Realization A v) :=
  suffice A v (fun q => cost (a q))
end FccHP.ProbeCost
