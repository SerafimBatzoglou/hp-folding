module

public import CubicHP.LastTest

/-! Filter invalid candidates and retain a best feasible answer,
    starting with the source approximation as a fallback. -/
@[expose] public section
namespace CubicHP.Threshold.Instance

variable {W : Type} (D : Instance W)
def better (x y : W) : Bool :=
  D.feasible x && if D.maximize then decide (D.value y ≤ D.value x)
                  else decide (D.value x ≤ D.value y)

def select : List W → W
  | [] => D.seed
  | x::xs => let y := select xs; if D.better x y then x else y

theorem feasible_select (seed : D.feasible D.seed = true) (xs : List W) :
    D.feasible (D.select xs) = true := by
  induction xs with
  | nil => exact seed
  | cons x xs ih =>
    simp only [select]
    split
    · rename_i h
      exact (Bool.and_eq_true _ _ |>.mp h).1
    · exact ih

theorem keep {x y : W} (h : D.better x y = true) {u v k : ℕ}
    (pass : D.test u v k y = true) : D.test u v k x = true := by
  rw [test_iff] at pass ⊢
  cases e : D.maximize <;> simp [better,e] at h pass ⊢
  · exact ⟨h.1,(Nat.mul_le_mul_left _ h.2).trans pass.2⟩
  · exact ⟨h.1,pass.2.trans (Nat.mul_le_mul_left _ h.2)⟩

theorem selects (seed : D.feasible D.seed = true) {u v k : ℕ} {x : W}
    {xs : List W} (m : x ∈ xs) (pass : D.test u v k x = true) :
    D.test u v k (D.select xs) = true := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [select]
    by_cases h : D.better y (D.select ys) = true
    · simp only [h,↓reduceIte]
      rcases List.mem_cons.mp m with rfl|mem
      · exact pass
      · exact D.keep h (ih mem)
    · simp only [h]
      rcases List.mem_cons.mp m with rfl|mem
      · apply D.keep _ pass
        have ok := ((D.test_iff ..).mp pass).1
        have f := D.feasible_select seed ys
        cases e : D.maximize <;> simp [better,e,ok,f] at h ⊢ <;> exact h.le
      · exact ih mem

end CubicHP.Threshold.Instance
