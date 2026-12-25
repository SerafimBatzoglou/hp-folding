module

public import CubicHP.GameRate

/-! Reinterpret the clause compiler output as a ternary test instance. -/
@[expose] public section
namespace CubicHP.Amplify

open Clause Constraint
variable {l m : ℕ}

def ternary (F : Formula l m) : Tests l m 3 where
  address i j := F.var (i,j)
  accepts i x := decide (∃ j, x j = F.sign (i,j))

theorem passes (F : Formula l m) (y : Assignment m) (i : Fin l) :
    (ternary F).accepts i (read (ternary F) y i) = true ↔ TrueAt F y i := by
  unfold Constraint.read
  simp [ternary,TrueAt]

theorem counted (F : Formula l m) (y : Assignment m) :
    violations (ternary F) y = failures F y := by
  ext i
  simp only [violations,failures,Finset.mem_filter,ne_eq,passes]

def toProblem (T : Tests l m 10) (pos : 0 < l) : Problem :=
  ⟨l*factor 10,vars l m 10,ternary (formula T),Nat.mul_pos pos (by decide)⟩

def Problem.rate (P : Problem) (y : P.State) := (P.errors y : ℚ) / P.rows

theorem to_sat (T : Tests l m 10) (pos : 0 < l) (x : Assignment m)
    (ok : ∀ i, T.accepts i (read T x i) = true) : (toProblem T pos).Sat :=
  ⟨extend T x,fun i => (passes _ _ _).mpr (complete T x ok i)⟩

theorem to_rate (T : Tests l m 10) (pos : 0 < l) (y : Assignment (vars l m 10)) :
    100 * LongCode.Game.rate T (project y) ≤ (compression:ℚ)*(toProblem T pos).rate y := by
  have err : (violations T (project y)).card ≤ (toProblem T pos).errors y := by
    change _ ≤ (violations (ternary (formula T)) y).card
    rw [counted]
    exact loss T y
  change 100*(_ / (l : ℚ)) ≤ (compression:ℚ) * (_ / ((l * factor 10 : ℕ):ℚ))
  have positive : (0:ℚ) < factor 10 := Nat.cast_pos.mpr (by decide)
  rw [Nat.cast_mul,compression,Nat.cast_mul,Nat.cast_ofNat,div_mul_eq_div_div,
    mul_assoc,mul_div_cancel₀ _ positive.ne']
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr err) (Nat.cast_nonneg _)) (by norm_num)

end CubicHP.Amplify
