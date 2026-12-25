module

public import FccHP.ClauseCostSplit

/-! Apply the proved cost bounds to the formula family inside Verifier.assemble at a computed query index. -/
@[expose] public section
namespace FccHP.ClauseCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Clause
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l t : S → ℕ} {T W : ℕ} {R : ℚ}
variable {G : ∀ s, Iterate.System (n s)} {F : ∀ s, Formula (v s) (l s)}

def formulas {N : Fin K → ℕ} (B : ∀ i, Iterate.System (N i)) :=
  Test.expanded (Test.Symbols.systems (fun i => (B i).codec) (fun i => (B i).checks))

theorem family {N : S → Fin K → ℕ} (B : ∀ s i, Iterate.System (N s i)) (j : S → Fin K)
    (p : Motion.Graph src (fun s => B s (j s))) :
    Plan src (fun s => formulas (B s) (j s)) := expanded p

def tests (R : ℚ) (K L : ℕ) (p : Input) (i : Fin K) :=
  (CompareCost.query R i.val p).tests L

theorem fromInput {p : S → Input} (a : Output src (fun s => (p s).pack))
    {j : S → Fin K} (b : Value src (fun s => (j s).val))
    (h : 1 < R) {L : ℕ} (pos : 0 < L) :
    Plan src (fun s => formulas (tests R K L (p s)) (j s)) :=
  expanded (G := fun s => tests R K L (p s) (j s))
    (CompareCost.generate (p := p) a (j := j) b h pos)

variable {P : Source.Problem} (A : Source.Algorithm P)

theorem fromSource (h : 1 < R) (K L : ℕ) (pos : 0 < L) :
    Plan (fun x : Data × Fin K => Batch.request x.2.val x.1)
      (fun x => formulas (tests R K L (A.input x.1)) x.2) := by
  obtain ⟨f,g,e⟩ := CompareCost.fromSource A h K pos
  exact expanded (G := fun x : Data × Fin K => tests R K L (A.input x.1) x.2)
    ⟨f,g,fun x => e x.1 x.2⟩

end FccHP.ClauseCost
