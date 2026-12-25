module

public import FccHP.CountWindows

/-! Transfer a local collision estimate to a global one by summing
over the centers near bad children. The window factor is at most 8. -/
@[expose] public section
namespace FccHP.Coding
variable {α β γ δ : Type} {X : Finset α} {Z : Finset Site} {S R n m K : ℕ}
  {loc : α → Site} {c : Site}

theorem factor (S : ℕ) : (2*(2*S)+1)^3 ≤ 8*(2*S+1)^3 := by
  have h := Nat.pow_le_pow_left (by omega : 2*(2*S)+1 ≤ 2*(2*S+1)) 3
  rw [Nat.mul_pow] at h
  exact h

theorem charge_windows (bad : Finset β) (atBad : β → Site)
    (X : Finset α) (loc : α → Site) (S n m : ℕ)
    (each : ∀ c, (window bad atBad S c).card * n ≤ (window X loc (2*S) c).card * m) :
    bad.card * n ≤ X.card * m * 8 := by
  let Z := bad.biUnion (fun i => box S (atBad i))
  have sum := Finset.sum_le_sum (s := Z) (fun c _ => each c)
  rw [← Finset.sum_mul,← Finset.sum_mul] at sum
  have eq : ∑ c ∈ Z, (window bad atBad S c).card = bad.card * (2*S+1)^3 :=
    count_exact bad atBad S
  rw [eq] at sum
  have upper := (count_upper X loc (2*S) Z).trans (Nat.mul_le_mul_left _ (factor S))
  have scaled := sum.trans (Nat.mul_le_mul_right m upper)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*S+1)^3 by
    exact Nat.pow_pos (by omega))
  exact (show bad.card*n*((2*S+1)^3) = bad.card*(2*S+1)^3*n by ac_rfl).le.trans
    (scaled.trans_eq (by ac_rfl))

end FccHP.Coding
