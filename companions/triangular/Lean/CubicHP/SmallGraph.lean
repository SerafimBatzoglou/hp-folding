module

public import CubicHP.MomentSpan
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The fixed graph acts on eight field coordinates. Each move uses
    two field elements and shrinks balanced energy on average. -/
@[expose] public section
namespace CubicHP.Mix

variable {F : Type} [Field F] [Fintype F] {m : ℕ}
def seed (F : Type) [Field F] (m : ℕ) : Moves (Space F m) (F × F) :=
  fun t => line t.1 t.2

theorem seed_walk (f : Space F m → ℚ) (x : Space F m) :
    walk (seed F m) f x = mean (fun i : F => walk (line i) f x) :=
  mean_pair (fun i => f (seed F m i x))

theorem seed_bound (f : Space F (m+1) → ℚ) (bal : balanced f) :
    energy (walk (seed F (m+1)) f) ≤ m * energy f / Fintype.card F := by
  classical
  rw [show walk (seed F (m+1)) f = _ from funext (seed_walk f)]
  refine (average_bound (fun i : F => walk (line i) f)).trans ?_
  exact div_le_div_of_nonneg_right (projection_bound (lines _) (few_directions m) bal)
    (size_pos F).le

def Shrinks {V A : Type} [Fintype V] [Fintype A] (G : Moves V A) (c : ℚ) :=
  ∀ f, balanced f → energy (walk G f) ≤ c * energy f

theorem small (size : 224 ≤ Fintype.card F) :
    Shrinks (seed F 8) (1/32) := by
  intro f bal
  apply (seed_bound (m := 7) f bal).trans
  apply (div_le_iff₀ (size_pos F)).mpr
  have h : (224 : ℚ) ≤ Fintype.card F := by exact_mod_cast size
  have e := mul_le_mul_of_nonneg_left h (nonneg f)
  norm_num
  linarith

end CubicHP.Mix
