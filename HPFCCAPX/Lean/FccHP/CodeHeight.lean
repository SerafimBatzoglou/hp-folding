module

public import FccHP.PVExistence

/-! Pick the least positive height with enough names. Above the
constant first level, the packet count is below the name count. -/
@[expose] public section
namespace FccHP.Coding
open Alphabet
variable {r s t h i : ℕ}

def Enough (r n h : ℕ) := 0 < h ∧ n ≤ 2^width r h

instance (n : ℕ) : Decidable (Enough r n h) := by unfold Enough; infer_instance

variable {n : ℕ}

theorem Large.cutoff (big : Large r) (n : ℕ) : Enough r n (n+1) := by
  have low := big.lower
  have a := big.rate_ge (n+1)
  have w : n ≤ width r (n+1) := le_trans (by omega : n ≤ rate r (n+1))
    (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  exact ⟨by omega,(Nat.lt_two_pow_self).le.trans (two_mono w)⟩

theorem Large.enough (big : Large r) (n : ℕ) : ∃ h, Enough r n h :=
  ⟨n+1,big.cutoff n⟩

def height (big : Large r) (n : ℕ) := Nat.find (big.enough n)

theorem height_ok (big : Large r) (n : ℕ) : Enough r n (height big n) :=
  Nat.find_spec (big.enough n)

theorem height_bound (big : Large r) (n : ℕ) : height big n ≤ n+1 :=
  Nat.find_min' (big.enough n) (big.cutoff n)

theorem width_upper (big : Large r) (n : ℕ) :
    width r (height big n) ≤ max (r^8) (n^2) := by
  have h := (height_ok big n).1
  cases eq : height big n with
  | zero => omega
  | succ i =>
    cases i with
    | zero =>
      rw [width_succ,rate]
      exact le_max_left _ _
    | succ i =>
      have prev : ¬ Enough r n (i+1) :=
        Nat.find_min (big.enough n) (show i+1 < height big n by omega)
      have less : 2^width r (i+1) < n := Nat.lt_of_not_ge (fun le => prev ⟨by omega,le⟩)
      apply le_max_of_le_right
      rw [show width r (i+1+1) = (width r (i+1))^2 by rw [width_succ,width,← Nat.pow_mul]]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans less).le 2

theorem Large.bits_pos (big : Large r) : 0 < r^4 :=
  Nat.pow_pos (by have := big.lower; omega)

theorem Large.linear (big : Large r) : 3*r ≤ r^4 := by
  have le := Nat.mul_le_mul_right r (show 3 ≤ r by have := big.lower; omega)
  rw [← pow_two] at le
  exact le.trans (Nat.pow_le_pow_right (by have := big.lower; omega) (by decide : 2 ≤ 4))

theorem packet_upper (big : Large r) (n : ℕ) :
    packets r (height big n) ≤ max (2^(2*r)) n := by
  have h := (height_ok big n).1
  cases eq : height big n with
  | zero => omega
  | succ i =>
    cases i with
    | zero =>
      apply le_max_of_le_left
      rw [packets,arity,rate,packets,Nat.mul_one]
    | succ i =>
      have prev : ¬ Enough r n (i+1) :=
        Nat.find_min (big.enough n) (show i+1 < height big n by omega)
      have less : 2^width r (i+1) < n := Nat.lt_of_not_ge (fun le => prev ⟨by omega,le⟩)
      exact le_max_of_le_right ((big.extent (i+1)).trans
        ((two_mono (big.at_level (i+1)).linear).trans less.le))

theorem packet_lower (big : Large r) (n : ℕ) :
    2^(2*r) ≤ packets r (height big n) := by
  have h := (height_ok big n).1
  cases eq : height big n with
  | zero => omega
  | succ i =>
    exact (two_mono (Nat.mul_le_mul_left 2 (big.rising i))).trans
      (Nat.le_mul_of_pos_right _ (packets_pos r i))

end FccHP.Coding
