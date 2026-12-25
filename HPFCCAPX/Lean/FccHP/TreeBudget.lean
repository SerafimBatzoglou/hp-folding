module

public import FccHP.Subblocks

/-! Sum the loss without rational arithmetic. At height h,
the normalized budget has the factor 1-2^(-h). -/
@[expose] public section
namespace FccHP.Coding
open Alphabet
variable {r s t h i : ℕ}

def Budget (r h D total good : ℕ) :=
  (total-good)*2^r*2^h ≤ total*(32*D)*(2^h-1)

variable {D A B C L : ℕ}

theorem Large.rate_ge (big : Large r) (i : ℕ) : r+i ≤ rate r i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have := (big.at_level i).grows
    have := (big.at_level i).lower
    rw [rate]
    omega

theorem Budget.step (big : Large r) (le : B ≤ A)
    (new : (A-B)*2^(rate r i) ≤ A*(16*D))
    (later : Budget r i D (B*L) C) : Budget r (i+1) D (A*L) C := by
  unfold Budget at later ⊢
  have first : (A*L-B*L)*2^r*2^i ≤ A*L*(16*D) := by
    rw [← Nat.sub_mul,Nat.mul_assoc _ (2^r),← Nat.pow_add]
    calc
      _ = (A-B)*2^(r+i)*L := by ac_rfl
      _ ≤ (A-B)*2^(rate r i)*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (two_mono (big.rate_ge i)))
      _ ≤ A*(16*D)*L := Nat.mul_le_mul_right _ new
      _ = _ := by ac_rfl
  have rest := later.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right L le)))
  have bl := Nat.mul_le_mul_right L le
  have add := Nat.mul_le_mul_right (2^i) (Nat.mul_le_mul_right (2^r)
    (show A*L-C ≤ (A*L-B*L)+(B*L-C) by omega))
  rw [Nat.add_mul,Nat.add_mul] at add
  have pos : 0 < 2^i := Nat.pow_pos (by decide)
  have step := Nat.mul_le_mul_right 2 (add.trans (Nat.add_le_add first rest))
  rw [Nat.pow_succ,← Nat.mul_assoc _ (2^i) 2]
  exact step.trans_eq (by
    rw [Nat.add_mul,show A*L*(16*D)*2 = A*L*(32*D) by
      rw [show 32 = 16*2 by decide]; ac_rfl]
    rw [Nat.mul_assoc _ (2^i-1),show 2^i*2-1 = 1+(2^i-1)*2 by omega,Nat.mul_add,Nat.mul_one])

theorem Budget.total (b : Budget r h D A B) : (A-B)*2^r ≤ A*(32*D) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^h from Nat.pow_pos (by decide))
  exact b.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

end FccHP.Coding
