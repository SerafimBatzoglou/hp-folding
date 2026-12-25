module

public import CubicHP.GraphTransfer

/-! An explicit power of two for the parameter in the threshold
    construction. It depends only on recovery constants and the
    threshold count, independently of all graph sizes. -/
@[expose] public section
namespace CubicHP.Threshold

def exponent (q Δ J : ℕ) := 4096 + 8*q*(10^50+192*Δ) + 100*J
def parameter (q Δ J : ℕ) := 2^exponent q Δ J

structure Ready (q Δ J r : ℕ) : Prop where
  big : 4096 ≤ r
  tail : 8*q*Graph.lossFactor Δ r < r^100
  error : 8*q*Graph.lossFactor Δ r*(r^100)^J < 2^r

theorem calibrate {q Δ J L : ℕ} (h : exponent q Δ J ≤ L) : Ready q Δ J (2^L) := by
  let r := 2^L
  unfold exponent at h
  have lt : L < r := Nat.lt_two_pow_self
  have size : 4096 ≤ L := by omega
  have big : 4096 ≤ r := by omega
  have rp : 0 < r := by omega
  have small : 8*q*Graph.lossFactor Δ r < r^29 := by
    unfold Graph.lossFactor
    rw [← Nat.mul_assoc, show r^29 = r*r^28 from Nat.pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos rp)
  refine ⟨big,small.trans_le (Nat.pow_le_pow_right rp (by decide)),?_⟩
  have b : 29+100*J ≤ L := by omega
  have square : L*L ≤ 2^L := by
    have := Code.expansion_factor size
    have dom := Nat.pow_le_pow_right (show 0 < L by omega) (show 2 ≤ 9 by decide)
    rw [← Nat.pow_two]
    omega
  refine (Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (Nat.pow_pos rp))).trans_le ?_
  rw [← Nat.pow_mul r 100 J,← Nat.pow_add r 29]
  change (2^L)^(29+100*J) ≤ 2^(2^L)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left L b).trans square)

theorem ready (q Δ J : ℕ) : Ready q Δ J (parameter q Δ J) := calibrate le_rfl

end CubicHP.Threshold
