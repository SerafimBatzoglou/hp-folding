module

public import SquareFold.Direct61Step4

/-! Validate that the indicated pairs include every case requiring
a direct mark comparison. -/
@[expose] public section
namespace SquareFold.Middle.Direct

def listed (b a : ℤ) : Prop :=
  (b = 20 ∧ a = 20) ∨
  (b = 21 ∧ a = 21) ∨
  (b = 22 ∧ a = 22) ∨
  (b = 22 ∧ a = 23) ∨
  (b = 22 ∧ a = 24) ∨
  (b = 22 ∧ a = 25) ∨
  (b = 22 ∧ a = 26) ∨
  (b = 22 ∧ a = 27) ∨
  (b = 22 ∧ a = 28) ∨
  (b = 22 ∧ a = 29) ∨
  (b = 22 ∧ a = 30) ∨
  (b = 23 ∧ a = 23) ∨
  (b = 23 ∧ a = 24)

instance (b a : ℤ) : Decidable (listed b a) := by unfold listed; infer_instance

theorem cover61 :
    (allBetween 15 30 fun b =>
      allBetween (max b 15) 30 fun a =>
        decide (b < a ∧ b < 22 ∨ 529 < 12*j 30 30 30 43 b a ∨ listed b a)) = true := by
  decide +kernel

theorem side61 : outer 30 30 30 22 = true := by
  refine between_intro fun b lo hi => between_intro fun a l h => ?_
  obtain other|bad|good := of_decide_eq_true (between (between cover61 lo hi) l h)
  · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true other))
  · exact Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr (.inl (decide_eq_true bad))))
  apply Bool.or_eq_true_iff.mpr
  right
  rcases good with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact unit20_20
  · exact unit21_21
  · exact unit22_22
  · exact unit22_23
  · exact unit22_24
  · exact unit22_25
  · exact unit22_26
  · exact unit22_27
  · exact unit22_28
  · exact unit22_29
  · exact unit22_30
  · exact unit23_23
  · exact unit23_24

end SquareFold.Middle.Direct
