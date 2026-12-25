module

public import SquareHP.Geometry

/-! Transfer relative HP approximation error to an absolute loss
    in the decoded matching. All inequalities are cross-multiplied. -/
@[expose] public section
namespace SquareHP.Rails.Instance

theorem ratio_deficit {D S O L a d : ℕ} (cap : S ≤ D)
    (draw : D ≤ O+L) (ratio : d*O ≤ (d+a)*S) : d*(D-S) ≤ d*L+a*D := by
  have h := Nat.mul_le_mul_left d draw
  rw [Nat.mul_add] at h
  rw [Nat.add_mul] at ratio
  have u := Nat.mul_le_mul_left a cap
  rw [Nat.mul_sub]
  omega

theorem scale_loss {H L C D S q m a d : ℕ} (loss : q ≤ m+C*(D-S)+H)
    (u : d*(D-S) ≤ d*L+a*D) : d*(q-m) ≤ C*(d*L+a*D)+d*H := by
  have e := Nat.mul_le_mul_left C u
  have r := Nat.mul_le_mul_left d loss
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm d C] at r
  rw [Nat.mul_sub]
  omega

variable {A : Instance} {M : Finset ℕ} {f : Fold A.word} {a d : ℕ}

theorem approx_loss (h : Approx f a d) (m : A.Feasible M) :
    d*(A.s.q-(A.decode f).card) ≤
      16000*(d*(5256*(A.s.q-M.card))+a*A.s.ceiling)+d*8003138 :=
  scale_loss (A.quality f).2 (ratio_deficit (A.upper f) (optimum_lower m) h.2)

theorem paper_loss (h : Approx f a d) (m : A.Feasible M) :
    d*(A.s.q-(A.decode f).card) ≤
      40000*(d*(5400*(A.s.q-M.card))+a*A.s.ceiling)+d*200000000 := by
  have low := optimum_lower m
  have l : A.s.ceiling ≤ optimum A.word + 5400*(A.s.q-M.card) := by omega
  exact scale_loss (A.soundness.2 f).2.2 (ratio_deficit (A.upper f) l h.2)

end SquareHP.Rails.Instance
