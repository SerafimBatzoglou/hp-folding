module

public import FccHP.RecoverCostScan

/-! Isolate the exact option-valued output of the single-word verifier. No success promise or approximation condition is needed to run it. -/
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

variable {b₀ : ℕ} {h : 2 ≤ b₀} {v : 1 < R}

def answers (h : 2 ≤ b₀) (v : 1 < R) (z : Format.Source) (p : ℕ → Site) :=
  let l := level b₀ h R
  let d := plan v (count b₀ l) z
  (Verifier.compile d.C (Compare.target 16) l).2 p

theorem exactResult (q : R < b₀) (z : Format.Source) (p : ℕ → Site) :
    (z.val.obj.compile z.val.mode z.val.baseline z.property.2 h v).2 p =
    (plan v (count b₀ (level b₀ h R)) z).result (answers h v z p) := by
  rw [Valuation.Objective.compile,Valuation.Objective.Presents.program,
    Problem.Plan.program,ite_eq_right (not_le.mpr q)]
  rfl

def Candidates (h : 2 ≤ b₀) (v : 1 < R) : Prop :=
  ∀ {S : Type} {src : S → Data} (z : S → Format.Source),
    Output src (fun s => (z s).val.pack) →
    Output src (fun s => Format.letters ((z s).target h v)) →
    ∀ f : ∀ s, Bits (StepCode.size ((z s).target h v)),
    Output src (fun s => List.ofFn (f s)) →
    ∀ i, Output src (fun s => data (answers h v (z s)
      (StepCode.points (StepCode.parse ((z s).target h v) (f s))) i))

theorem onSteps (q : R < b₀) (w : Candidates h v) : OnSteps h v := by
  intro S src z a b f g _
  let p := fun s => StepCode.points (StepCode.parse ((z s).target h v) (f s))
  exact (resultCost (z := z) (u := fun s => answers h v (z s) (p s)) v a
    (w z a b f g)).congr fun s => congrArg List.ofFn (exactResult q (z s) (p s)).symm

theorem suffice (A : Source.Algorithm P) (v : 1 < R) (w : R < A.b → Candidates A.lower v) :
    Nonempty (Stream.Realization A v) :=
  machines A v (fun q => onSteps q (w q))
end FccHP.RecoverCost
