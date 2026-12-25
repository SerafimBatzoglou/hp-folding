module

public import FccHP.CompareReading

/-! Both families have the same multiplicity per starting position, with no arithmetic on explicit port lists. -/
@[expose] public section
namespace FccHP.Compare
open Expander Mix Power Normalize
variable {V X I J A : Type} {m n N t : ℕ}

def multiplicity (t : ℕ) := (16*degree)^(2*t)*(2*t-1)*t

theorem main_size : Fintype.card (Main m N t) = count m N * multiplicity t := by
  rw [Fintype.card_prod,Power.size,Fintype.card_fin,Fintype.card_fin,card_tags]
  simp only [multiplicity,Nat.mul_assoc]

theorem trial_size : Fintype.card (Trial Tags t) = multiplicity t := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fin,card_tags]
  exact Nat.mul_comm _ _

theorem side_size : Fintype.card (Side m N t) = marks m N * multiplicity t := by
  rw [Fintype.card_prod,trial_size,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; rfl

theorem total_size : Fintype.card (Tests m N t) =
    (count m N + marks m N) * multiplicity t := by
  rw [Fintype.card_sum,main_size,side_size,Nat.add_mul]

theorem weights (pos : 0 < t) (h : 0 < N) (le : N ≤ m) :
    0 < Fintype.card (Tests m N t) ∧
    Fintype.card (Tests m N t) ≤ 2*Fintype.card (Main m N t) ∧
    Fintype.card (Tests m N t) ≤ 5*Fintype.card (Side m N t) ∧
    Fintype.card (Tests m N t) ≤ 6*m*multiplicity t := by
  have a := size_count h le
  have b := size_mark h le
  have p : 0 < multiplicity t :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (by omega)) pos
  rw [total_size,main_size,side_size,← Nat.mul_assoc,← Nat.mul_assoc]
  exact ⟨Nat.mul_pos (by omega) p,Nat.mul_le_mul_right _ (by omega),
    Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_right _ (by omega)⟩

end FccHP.Compare
