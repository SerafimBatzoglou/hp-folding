module

public import CubicHP.StackAccessors

/-! The exact scaled quotient and a remainder at most the divisor, including the strict integer threshold. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Scale

def quot (d c z : ℕ) := (z-c) / d
def rem (d c z : ℕ) := z - d * quot d c z

theorem partition (d c z : ℕ) : d * quot d c z + rem d c z = z :=
  Nat.add_sub_of_le ((Nat.mul_div_le _ _).trans (Nat.sub_le z c))

theorem small {d c : ℕ} (p : 0 < d) (h : c ≤ 1) (z : ℕ) : rem d c z ≤ d := by
  have a := Nat.div_add_mod (z-c) d
  have b := Nat.mod_lt (z-c) p
  unfold rem quot
  omega

theorem shift {d c : ℕ} (p : 0 < d) (h : c ≤ 1) (z v : ℕ) :
    let w := 2*rem d c z+v
    quot d c (2*z+v) = 2*quot d c z + quot d c w ∧
    rem d c (2*z+v) = rem d c w := by
  intro w
  have e : 2*z+v = d*(2*quot d c z) + w := by
    rw [show d*(2*quot d c z) = 2*(d*quot d c z) by ring]
    unfold w
    have := partition d c z
    omega
  have b : 2*z+v-c = d*(2*quot d c z)+(w-c) := by
    by_cases a : z = 0
    · subst z
      simp [w,rem,quot]
    · have l := Nat.mul_div_le (z-c) d
      have t : c ≤ w := by unfold w rem quot; omega
      rw [e,Nat.add_sub_assoc t]
  have q : quot d c (2*z+v) = 2*quot d c z + quot d c w := by
    unfold quot at *
    rw [b,Nat.mul_add_div p]
  refine ⟨q,?_⟩
  have a := partition d c (2*z+v)
  rw [q,Nat.mul_add] at a
  have := partition d c w
  omega

theorem carry_bound {d c : ℕ} (p : 0 < d) (h : c ≤ 1) (z v : ℕ) :
    quot d c (2*rem d c z+v) ≤ 2*d+v := by
  refine (Nat.div_le_self _ _).trans ?_
  have := small p h z
  omega

end CubicHP.Machine.Stack.Scale
