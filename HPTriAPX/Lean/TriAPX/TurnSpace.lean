module
public import TriAPX.TurnIndex

/-! Turn anchors lie well inside the notch with 1000E pitch on
the two last turns. Earlier turns on one side are at least 20M apart. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions)

def outward (t : ℕ) := (30+10*(t : ℤ))*P.M
def delta (j : ℕ) := 1000*P.E*(j : ℤ)
def reach (f : Bool) (i : ℕ) := P.outward (P.turn f i) + P.delta (i-P.stem f)

theorem pitch {i j : ℕ} (gt : i < j) :
    P.delta i + 1000*P.E ≤ P.delta j := by
  have := P.room
  have t := mul_le_mul_of_nonneg_left (show (i : ℤ)+1 ≤ j by omega) (show 0 ≤ 1000*P.E by omega)
  rw [mul_add,mul_one] at t
  exact t

theorem groupWidth {j : ℕ} (h : j ≤ P.g) :
    0 ≤ P.delta j ∧ 1000*P.delta j ≤ P.T := by
  have := P.room
  have t := mul_le_mul_of_nonneg_left (show (j : ℤ) ≤ P.g+1 by omega) (show 0 ≤ 1000*P.E by omega)
  have p := P.spacing.2.2.2
  rw [mul_assoc 1000000,mul_comm ((P.g : ℤ)+1)] at p
  rw [mul_assoc 1000 P.E ((P.g : ℤ)+1), ←delta] at t
  exact ⟨mul_nonneg (by omega) (by omega),by omega⟩

theorem turnGap {t r : ℕ} (h : t+2 ≤ r) :
    P.outward t + 20*P.M ≤ P.outward r := by
  have := P.room
  have g := mul_le_mul_of_nonneg_right (show 30+10*(t : ℤ)+20 ≤ 30+10*(r : ℤ) by omega)
    (show 0 ≤ P.M by omega)
  rw [add_mul] at g
  exact g

theorem turnBound {t : ℕ} (h : t ≤ P.q+1) :
    30*P.M ≤ P.outward t ∧ P.outward t + 10*P.M ≤ P.west := by
  have := P.room
  unfold outward west
  rw [←add_mul]
  exact ⟨mul_le_mul_of_nonneg_right (by omega) (by omega),
    mul_le_mul_of_nonneg_right (by omega) (by omega)⟩

theorem limits (f : Bool) {i : ℕ} (lo : P.initial f ≤ i) (hi : i < P.count f) :
    30*P.M ≤ P.reach f i ∧ P.reach f i+P.stripWidth f i+8*P.M ≤ P.west := by
  have := P.turnBound (P.cover f i lo hi).1
  unfold count at hi
  have := P.groupWidth (j := i-P.stem f) (by omega)
  have := P.widthBound f i
  have := P.room
  have := P.buffer
  unfold reach
  omega

theorem spread (f : Bool) {i j : ℕ} (lo : P.initial f ≤ i) (lt : i < j) (hi : j < P.count f) :
    1000*P.E ≤ P.reach f j - P.reach f i := by
  have := P.room
  have := P.buffer
  unfold count at hi
  have := P.groupWidth (j := i-P.stem f) (by omega)
  have := P.groupWidth (j := j-P.stem f) (by omega)
  unfold reach
  rcases P.order f lo lt with v | ⟨a,e⟩
  · have := P.turnGap v
    omega
  have := P.pitch (i := i-P.stem f) (j := j-P.stem f) (by omega)
  rw [e]
  omega

end TriAPX.Patch.Dimensions
