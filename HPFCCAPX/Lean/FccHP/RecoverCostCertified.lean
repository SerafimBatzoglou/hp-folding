module

public import FccHP.RecoverCostValid

/-! The decoder obligation restricted to correctly sized self-avoiding step strings. Derive the full response on arbitrary binary strings by the verified FCC test. -/
@[expose] public section
namespace FccHP.RecoverCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex)
variable {S X : Type} {src a b : S → Data} {i j k n : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {P : Source.Problem} {A : Source.Algorithm P}

variable {b₀ : ℕ} {h : 2 ≤ b₀} {v : 1 < R}

def OnSteps (h : 2 ≤ b₀) (v : 1 < R) : Prop :=
  ∀ {S : Type} {src : S → Data} (z : S → Format.Source),
    Output src (fun s => (z s).val.pack) →
    Output src (fun s => Format.letters ((z s).target h v)) →
    ∀ f : ∀ s, Protect.Bits (StepCode.size ((z s).target h v)),
    Output src (fun s => List.ofFn (f s)) →
    (∀ s, StepCode.Valid (StepCode.parse ((z s).target h v) (f s))) →
    Output src (fun s => List.ofFn
      (((z s).val.obj.compile (z s).val.mode (z s).val.baseline (z s).property.2 h v).2
        (StepCode.points (StepCode.parse ((z s).target h v) (f s)))))

theorem allStrings (u : OnSteps h v) (z : S → Format.Source)
    (p : Output src (fun s => (z s).val.pack))
    (q : Output src (fun s => Format.letters ((z s).target h v)))
    (w : Output src a) :
    Output src (fun s => (z s).recover h v (a s)) := by
  let H := fun s => legal ((z s).target h v) (a s)
  refine branch (H := H) (feasible q w) ?_ ?_
  · let g := fun x : Subtype H => x.val
    have info := fun x : Subtype H => (legal_iff _ _).mp x.property
    choose f e d using info
    have y := input (fun x => src (g x))
    have m := u (fun x => z (g x)) (GateTape.post p g y) (GateTape.post q g y)
      f ((GateTape.post w g y).congr e) d
    exact m.congr fun x => by
      rw [e x]
      exact (accepted h v _ _ (d x)).symm
  · let g := fun x : {s // ¬ H s} => x.val
    have m := (GateTape.objective (fun s => (z s).val) p).baseline
    exact (GateTape.post m g (input (fun x => src (g x)))).congr fun x =>
      (rejected h v _ _ x.property).symm
end FccHP.RecoverCost
