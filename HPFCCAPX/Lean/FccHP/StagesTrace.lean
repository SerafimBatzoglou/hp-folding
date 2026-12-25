module

public import FccHP.GateTapeAmplifier

/-! A bounded string-valued trace may use the original input, current state, and index of any valid transition. The total extension is capped outside the intended family. -/
@[expose] public section
namespace FccHP.Stages
open Port (endpoint Fast)
open Program NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N t : ℕ}

theorem run (v : Value src n) (b : Value src m) (w : S → ℕ → Data)
    (start : Output src (fun s => w s 0))
    (bound : ∀ s k, k ≤ n s → (w s k).length ≤ m s)
    (step : ∀ {X : Type} {r : X → Data} (g : X → S), Output r (fun x => src (g x)) →
      ∀ j : ∀ x, Fin (n (g x)), Value r (fun x => (j x).val) →
      Output r (fun x => w (g x) (j x).val) → Output r (fun x => w (g x) ((j x).val+1))) :
    Output src (fun s => w s (n s)) := by
  let a := fun s k => Batch.pack k (src s) (w s k)
  let u := fun x : Batch.Items n => a x.1 x.2.val
  obtain ⟨l,p,d⟩ := Batch.read (src := u) (i := fun x => x.2.val)
    (a := fun x => src x.1) (b := fun x => w x.1 x.2.val) (input u)
  have t := step (fun x : Batch.Items n => x.1) p (fun x => x.2) l d
  obtain ⟨f,h,e⟩ := Batch.packCost (l.add (constant u 1)) p t
  have y := input src
  have c := ((v.add b).add (y.length.mul (constant src 2))).add (constant src 2)
  have o := Limit.exact h v c a (Batch.packCost (constant src 0) y start)
    (fun s k h => e ⟨s,⟨k,h⟩⟩) (by
      intro s k h
      have := bound s k h
      rw [show a s k = _ from rfl,Batch.packLen]
      omega)
  exact (Batch.read (i := n) (a := src) (b := fun s => w s (n s)) o).2.2

end FccHP.Stages
