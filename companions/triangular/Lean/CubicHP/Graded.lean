module

public import CubicHP.ThresholdWord
import Mathlib.Tactic.Ring.Basic

/-! A source instance with a feasible baseline. The reduction sees
    neither an optimum value nor an index of the last feasible test. -/
@[expose] public section
namespace CubicHP.Threshold

structure Instance (W : Type) where
  feasible : W → Bool
  value : W → ℕ
  maximize : Bool
  seed : W

namespace Instance
variable {W : Type} (D : Instance W)

def ratio (num den : ℕ) (y : W) :=
  D.feasible y = true ∧ ∀ x, D.feasible x = true →
    if D.maximize then den*D.value x ≤ num*D.value y else den*D.value y ≤ num*D.value x

def test (num den i : ℕ) (x : W) : Bool :=
  D.feasible x && if D.maximize then decide (num^i*D.value D.seed ≤ den^i*D.value x)
    else decide (num^i*D.value x ≤ den^i*D.value D.seed)

theorem test_iff (u v i : ℕ) (x : W) : D.test u v i x = true ↔
    D.feasible x = true ∧
    if D.maximize then u^i*D.value D.seed ≤ v^i*D.value x
    else u^i*D.value x ≤ v^i*D.value D.seed := by
  cases e : D.maximize <;> simp [test,e]

variable {u v : ℕ}
theorem down {i j x y : ℕ} (vu : v ≤ u) (pv : 0 < v) (ij : i ≤ j)
    (h : u^j*x ≤ v^j*y) : u^i*x ≤ v^i*y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ij
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := d) pv)
  rw [Nat.pow_add,Nat.pow_add] at h
  rw [show v^d*(u^i*x) = u^i*v^d*x by ring,show v^d*(v^i*y) = v^i*v^d*y by ring]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left vu d))).trans h

theorem mono {i j : ℕ} {x : W} (vu : v ≤ u) (pv : 0 < v) (ij : i ≤ j)
    (h : D.test u v j x = true) : D.test u v i x = true := by
  rw [test_iff] at h ⊢
  refine ⟨h.1,?_⟩
  have q := h.2
  split at q <;> simp_all only [↓reduceIte] <;> exact down vu pv ij q

end Instance

end CubicHP.Threshold
