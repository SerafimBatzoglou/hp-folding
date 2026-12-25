module

public import FccHP.TableProjection

/-! The three internal tests are aggregated with equal weight. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {A : Type} [Fintype A] [DecidableEq A]

def total (f : Answers A) := defect f + complement f + masked f

theorem parts (f : Answers A) :
    0 ≤ defect f ∧ 0 ≤ complement f ∧ 0 ≤ masked f := by
  have u {X : Type} [Fintype X] (g : X → ℚ) (p : ∀ x, 0 ≤ g x) : 0 ≤ avg g :=
    Finset.expect_nonneg (fun i _ => p i)
  exact ⟨u _ (fun _ => u _ (fun _ => err_nonneg _ _)),u _ (fun _ => err_nonneg _ _),
    u _ (fun _ => u _ (fun _ => u _ (fun _ => err_nonneg _ _)))⟩

theorem total_nonneg (f : Answers A) : 0 ≤ total f := by
  obtain ⟨a,b,c⟩ := parts f
  unfold total
  linarith

theorem of_total {f : Answers A} (h : total f < 1/64) : Pass f := by
  obtain ⟨a,b,c⟩ := parts f
  unfold total at h
  constructor <;> linarith

theorem total_exact (i : A) : total (eval i) = 0 := by
  obtain ⟨a,b,c⟩ := perfect i
  unfold total eval
  rw [a,b,c]; norm_num

theorem shift_nonneg (f : Answers A) (u : A → Bit) (b : Bit) : 0 ≤ shift f u b :=
  Finset.expect_nonneg (fun _ _ => err_nonneg _ _)

theorem projection_nonneg {C : Type} [Fintype C] [DecidableEq C] (π : C → A)
    (f : Answers C) (g : Answers A) : 0 ≤ projection π f g :=
  Finset.expect_nonneg (fun _ _ => shift_nonneg _ _ _)

end FccHP.Table
