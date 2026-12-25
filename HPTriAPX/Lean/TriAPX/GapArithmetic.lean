module
public import TriAPX.Ceiling

/-! The numerical part of the fixed gap with inverse integer source
fraction 1/g. The improved decoder constants reduce the required period. -/
@[expose] public section
namespace TriAPX
variable {v n p d g : ℕ}

/-- A source instance on which every assignment fails at least 1/g of the clauses. -/
def Formula.Far (F : Formula v n) (g : ℕ) := ∀ a, n ≤ g*(failures F a).card

theorem gap_arithmetic {loss u : ℕ} (pos : 0 < p)
    (period : 1936*d*g ≤ p) (far : n ≤ g*u)
    (budget : u*p ≤ (82*loss*p+968*n)*d) : n ≤ 164*d*g*loss := by
  have h₁ := Nat.mul_le_mul_right p far
  have h₂ := Nat.mul_le_mul_left g budget
  have h₃ := Nat.mul_le_mul_right n period
  apply Nat.le_of_mul_le_mul_right _ pos
  have a : g*(u*p) = g*u*p := by ring
  have b : 2*(g*((82*loss*p+968*n)*d)) = 164*d*g*loss*p+1936*d*g*n := by ring
  rw [Nat.mul_comm p n] at h₃
  omega

def gapFactor (d g b : ℕ) := 164*d*g*upperRate b

theorem gapFactor_large {b : ℕ} (degree : 1 ≤ d) (fraction : 1 ≤ g) :
    1 < gapFactor d g b := by
  have a : 1 ≤ d*g := Nat.mul_le_mul degree fraction
  have h : 2 ≤ upperRate b := by unfold upperRate; omega
  unfold gapFactor
  rw [Nat.mul_assoc 164 d g]
  exact lt_of_lt_of_le (by decide : 1 < 164*1*2)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) h)

/-- A strict separation from the saturation case. -/
def Below (w : Word) (k : ℕ) :=
  0 < ceiling w ∧ 1 < k ∧ k * optimum w ≤ (k-1) * ceiling w

theorem below_of_loss {w : Word} {k : ℕ} (cap : Isolated w) (large : 1 < k)
    (pos : 0 < ceiling w) (loss : ceiling w ≤ k*(ceiling w-optimum w)) : Below w k := by
  have le := optimum_ceiling cap
  rw [Nat.mul_sub] at loss
  refine ⟨pos,large,?_⟩
  have a := Nat.mul_le_mul_left k le
  rw [Nat.sub_mul,Nat.one_mul]
  omega

theorem Below.strict {w : Word} {k : ℕ} (h : Below w k) : optimum w < ceiling w := by
  obtain ⟨pos,large,bd⟩ := h
  by_contra! no
  have := Nat.mul_le_mul_left k no
  have t := Nat.mul_lt_mul_of_pos_right (show k-1 < k by omega) pos
  omega

end TriAPX
