module
public import TriAPX.CircuitBatch

/-! Fit the actual triangular denominator under the companion
piecewise-linear ratio map, with a new geometry-dependent constant. -/
@[expose] public section
namespace TriAPX.Patch.GapParameters
open CubicHP.Threshold

variable (G : GapParameters)

def budget := 4*(G.weights 1).loss*upperRate (G.maxTag 1)+2

private theorem linear {t r : ℕ} (p : 1 ≤ r) (s : t ≤ r) :
    upperRate (G.maxTag t) ≤ upperRate (G.maxTag 1)*r := by
  have aux (a b : ℕ) : a + t*b ≤ (a + 1*b)*r := by
    rw [Nat.add_mul,one_mul,Nat.mul_comm b]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ p) (Nat.mul_le_mul_right _ s)
  have e (k : ℕ) : upperRate (G.maxTag k) =
      8000*(4*(88+2*Code.palette+4)+6) + k*(8000*4*4*G.period) := by
    unfold upperRate maxTag
    ring
  rw [e t,e 1]
  exact aux _ _

private theorem term {t r : ℕ} (p : 1 ≤ r) (s : t ≤ r) :
    4*(G.weights t).loss*(G.weights t).cap*t+2 ≤
      8*G.budget*CubicHP.Graph.lossFactor 0 r := by
  let a := 4*(G.weights 1).loss
  let b := upperRate (G.maxTag 1)
  have u : (G.weights t).cap ≤ b*r := G.linear p s
  have z : 1 ≤ r^2 := Nat.pow_pos p
  calc
    _ ≤ a*(b*r)*r+2 := Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul_left a u) s) _
    _ = a*b*r^2 + 2 := by ring
    _ ≤ (a*b+2)*r^2 := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ z) _
    _ ≤ _ := by
      apply Nat.mul_le_mul (Nat.le_mul_of_pos_left G.budget (by decide : 0 < 8))
      exact (Nat.pow_le_pow_right p (by decide : 2 ≤ 28)).trans
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 10^50+192*0))

theorem fits (t : ℕ) :
    (G.weights t).denom ≤ 2 ^ parameter G.budget 0 t := by
  let r := parameter G.budget 0 t
  have h := ready G.budget 0 t
  have s : t ≤ r := by
    have e : t ≤ exponent G.budget 0 t := by unfold exponent; omega
    exact e.trans Nat.lt_two_pow_self.le
  have p : 1 ≤ r := le_trans (by decide) h.big
  have u := G.term p s
  have l : (G.weights t).cost ≤ (G.weights t).cap := by
    change releaseRate (G.maxTag t) ≤ upperRate (G.maxTag t)
    exact Nat.mul_le_mul_right _ (by decide : 8 ≤ 8000)
  have k : (G.weights t).radix ≤ r^100 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right t (Nat.mul_le_mul_left _ l)) 2).trans
      (u.trans h.tail.le)
  exact Nat.succ_le_of_lt ((Nat.mul_le_mul
    ((Nat.le_add_right _ 2).trans u) (Nat.pow_le_pow_left k t)).trans_lt h.error)

end TriAPX.Patch.GapParameters
