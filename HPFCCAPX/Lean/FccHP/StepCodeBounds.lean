module

public import FccHP.StepCodeWitness

/-! Uniform coordinate bounds, even on malformed strings, and rejection of every reserved step code. -/
@[expose] public section
namespace FccHP.StepCode
open Protect
variable {w : Word} {n : ℕ}

theorem unit : ∀ i, let s := step i;
    -1 ≤ s.1 ∧ s.1 ≤ 1 ∧ -1 ≤ s.2.1 ∧ s.2.1 ≤ 1 ∧ -1 ≤ s.2.2 ∧ s.2.2 ≤ 1 := by decide

theorem bounded (s : Steps w) (j : ℕ) :
    let p := trace s j;
    -(j:ℤ) ≤ p.1 ∧ p.1 ≤ j ∧ -(j:ℤ) ≤ p.2.1 ∧ p.2.1 ≤ j ∧
    -(j:ℤ) ≤ p.2.2 ∧ p.2.2 ≤ j := by
  induction j with
  | zero => simp [trace]
  | succ j ih =>
    rw [trace]
    by_cases h : j < w.length-1
    · have e := unit (s ⟨j,h⟩)
      simp only [dite_eq_left h,Prod.fst_add,Prod.snd_add] at *
      omega
    simp only [dite_eq_right h,add_zero] at *
    omega

theorem allowed (s : Steps w) (h : Valid s) (i : Fin (w.length-1)) : (s i).val < 12 := by
  apply (step_ok _).mp
  have g := h.2.2 ⟨i.val,by omega⟩ ⟨i.val+1,by omega⟩ rfl
  change trace s (i.val+1) - trace s i.val ∈ dirs at g
  rwa [trace,dite_eq_left i.isLt,add_sub_cancel_left] at g
end FccHP.StepCode
