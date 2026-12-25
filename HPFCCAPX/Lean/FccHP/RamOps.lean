module

public import FccHP.RamCode

/-! Value and resource obligations for elementary terms and binary expressions. -/
@[expose] public section
namespace FccHP.Machine
open Scan Format NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i n : ℕ} {σ τ υ : Store} {e ρ : Env} {x y : Term}

theorem binary_eq (o : Op) (l d : Expr) (σ : Store) :
    (binary l d o).eval σ = o.apply (l.eval σ) (d.eval σ) := by
  cases o <;> try rfl
  all_goals
    by_cases h : l.eval σ = 1 <;> by_cases g : d.eval σ = 1 <;>
      simp [binary,Expr.eval,Op.apply,flag,h,g]

theorem binary_bound (o : Op) (h : 100 ≤ B) (hi : r+1 < 100)
    (hl : σ r ≤ B) (hv : o.apply (σ r) (σ (r+1)) ≤ B) :
    ExprBoundedIn B σ (binary (.reg r) (.reg (r+1)) o) := by
  cases o <;> simp only [binary,ExprBoundedIn,Expr.eval,Op.apply] at * <;>
    try omega
  all_goals
    by_cases p : σ r = 1 <;> by_cases q : σ (r+1) = 1 <;>
      simp [p,q] <;> omega

theorem set (h : 100 ≤ B) (hi : r < 100) (z : Expr) (hb : ExprBoundedIn B σ z)
    {v : ℕ} (he : z.eval σ = v) : Run B r σ (.assign r z) v :=
  ⟨⟨by omega,hb⟩,by rw [eval_assign]; exact frame_write σ _ le_rfl hi,by simp [he]⟩

theorem constant (v : ℕ) : Compiles (.num v) := by
  intro u a B r ρ e σ h _ _ hi hb
  simp only [width] at hi
  simp only [Term.charge,Term.eval] at hb
  rw [compile]
  exact set h.big (by omega) (.const v) (show v ≤ B by omega) rfl

theorem variable_reg (j : ℕ) : Compiles (.reg j) := by
  intro u a B r ρ e σ h l _ hi _
  have g := l.below j
  have b := h.big
  rw [compile]
  exact set h.big (by omega) (.reg (ρ j)) (show ρ j ≤ B by omega) (l.value _)

theorem length (t : Bool) : Compiles (.len t) := by
  intro u a B r ρ e σ h _ _ hi _
  have g := len_lt t
  have b := h.big
  rw [compile]
  exact set h.big (by omega) (.reg (lengthReg t)) (show lengthReg t ≤ B by omega) (h.len _)

end FccHP.Machine
