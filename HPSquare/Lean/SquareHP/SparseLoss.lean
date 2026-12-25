module

public import SquareHP.DecoderLoss

/-! Normalize the loss for a sparse list of triples with at most
    one selected padding entry. The bound fits Threshold.squeeze. -/
@[expose] public section
namespace SquareHP.Rails.Instance

theorem sparse_estimate {g t j D m a B k : ℕ}
    (sparse : m ≤ 1296*g) (cap : D ≤ 20000000000*m)
    (scale : B ≤ g) (small : a ≤ 2)
    (loss : B*(g-t) ≤ 16000*(B*(5256*j)+a*D)+B*8003138)
    (padding : t ≤ k+1) :
    B*(g-k) ≤ 10^18*(g+B*j) := by
  have h := Nat.mul_le_mul_left B (show g-k ≤ g-t+1 by omega)
  have u := Nat.mul_le_mul_right D small
  rw [Nat.mul_add,Nat.mul_one] at h
  rw [Nat.mul_left_comm B 5256,Nat.mul_comm B 8003138] at loss
  omega

variable {A : Instance} {M : Finset ℕ} {f : Fold A.word} {a d k : ℕ}

theorem sparse_loss (h : Approx f a d) (m : A.Feasible M)
    (sparse : A.s.m ≤ 1296*A.s.q) (scale : d ≤ A.s.q) (allow : a ≤ 2)
    (padding : (A.decode f).card ≤ k+1) :
    d*(A.s.q-k) ≤ 10^18*(A.s.q+d*(A.s.q-M.card)) :=
  sparse_estimate sparse A.s.linear scale allow (approx_loss h m) padding

end SquareHP.Rails.Instance
