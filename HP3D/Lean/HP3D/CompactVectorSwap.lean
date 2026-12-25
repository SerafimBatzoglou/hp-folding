module

public import HP3D.CompactVectorDual

/-! A common coefficient matrix can be checked in both assignments of the scans to the compact edges. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Vector
open HP3D.Wide

def exchange (i : ℕ) :=
  if 27 ≤ i && i ≤ 64 then i+286 else if 313 ≤ i && i ≤ 350 then i-286 else i

def flip (m : Matrix) : Matrix := m.map fun a => (exchange a.1,a.2)

theorem flipped (z : ℕ → ℝ) (i : ℕ) (m : Matrix) :
    amount z i (flip m) = amount (z ∘ exchange) i m := by
  induction m with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a,b⟩ := t
    change b i*z (exchange a) + amount z i (flip ts) = _
    rw [ih]
    rfl

def Paired (n : ℕ) (m : Matrix) : Prop :=
  ∀ p : ArcId → ℝ, Flow p → ∀ i < n, 0 ≤ amount (col p) i m ∧
    0 ≤ amount (col p ∘ exchange) i m

theorem paired {k n : ℕ} {m : Matrix} {a b : Witness}
    (l : check k n m a) (r : check k n (flip m) b) : Paired n m := by
  intro p h i e
  refine ⟨sound l h e,?_⟩
  rw [← flipped]
  exact sound r h e

end Vector

end
end HP3D.Profile.Compact
