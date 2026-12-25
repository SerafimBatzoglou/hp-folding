module

public import CubicHP.Names

/-! Reduce the remaining symbol-map obligation to the raw image-size
    inequality for the polynomial code in LOCAL_CODES. -/
@[expose] public section
namespace CubicHP.Code

def ImageBound {r : ℕ} (γ : Family r) :=
  ∀ (i : ℕ) (s : Finset (Alphabet r (i+1))), s.card ≤ 2^(20*scale r i) →
    s.card * (ports r i - 20*scale r i*(bits r (i+1)-1)) ≤
      ((s ×ˢ Finset.univ).image (γ i)).card

theorem clear_loss {a q k m D : ℕ} (image : a*(q-k) ≤ m) (loss : D*k ≤ q) :
    D*(a*q) ≤ D*m + a*q := by
  have hi : a*q ≤ m + a*k := by
    rw [Nat.mul_sub] at image
    omega
  have h := Nat.mul_le_mul_left D hi
  rw [Nat.mul_add,Nat.mul_left_comm D a k] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left a loss) _)

theorem loss_factor {r : ℕ} (h : 4096 ≤ r) (i : ℕ) :
    rate r i * (20*scale r i*(bits r (i+1)-1)) ≤ ports r i := by
  have a := expansion_factor (h.trans (scale_le r i))
  have b := Nat.mul_le_mul_left (20*scale r i) (Nat.sub_le (bits r (i+1)) 1)
  rw [bits_step,Nat.mul_assoc 20 _ (_^8),← Nat.pow_succ'] at b
  rw [bits_step,ports,two_mul,Nat.pow_add]
  exact Nat.mul_le_mul_left _ (b.trans a)

theorem ImageBound.valid {r : ℕ} {γ : Family r} (exp : ImageBound γ) (h : 4096 ≤ r) :
    Valid γ :=
  fun i s small => clear_loss (exp i s small) (loss_factor h i)

end CubicHP.Code
