module

public import FccHP.IterateTester

/-! Recover actual verifier witnesses from one unrestricted FCC fold given exact presentations, with no proximity assumption. -/
@[expose] public section
namespace FccHP.Iterate
open Expander Mix Power Normalize Compare
variable {V X Y I J A : Type} {m n N t : ℕ}

open Test.Symbols Protect
variable {l : ℕ}

variable {k : ℕ} {lengths : Fin k → ℕ}
  {accept : ∀ i, Bits (lengths i) → Bool}
  {B : ∀ i, System (length (lengths i))}

def Output (B : ∀ i, System (length (lengths i))) (accept : ∀ i, Bits (lengths i) → Bool)
    (t u : ℕ) :=
  Protect.Guarantee (fun i => ((B i).amplified t).codec)
    (fun i => ((B i).amplified t).checks) (fun i => ((B i).amplified t).inputs)
    accept (Graded.parameter k (Test.target (2*4) (32*t)) u)
    (Graded.parameter_ok k (Test.target (2*4) (32*t)) u).1

theorem family (h : 0 < k) (pos : ∀ i, 0 < lengths i)
    (p : ∀ i, Exact (B i) (valid (accept i))) (big : target 16 ≤ t) (u : ℕ) :
    Output B accept t u := by
  have good := fun i => (p i).amplified big
  exact Protect.from_testers (fun i => ((B i).amplified t).codec) h
    (fun i => (good i).pos.trans_le (good i).enough) pos
    (fun i => (p i).tester (pos i) big) u

theorem fixed (h : 0 < k) (pos : ∀ i, 0 < lengths i)
    (p : ∀ i, Exact (B i) (valid (accept i))) (u : ℕ) :
    Output B accept (target 16) u := family h pos p le_rfl u
end FccHP.Iterate
