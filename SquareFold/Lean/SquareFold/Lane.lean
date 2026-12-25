module

public import Mathlib.Data.Nat.ModEq

/-! Little-endian 128-bit fields in an arbitrary natural number.
All operations below are proved in the kernel. In particular the arithmetic
identities require explicit bounds across the entire input. -/
@[expose] public section
namespace SquareFold.Lane

def B : ℕ := 2^128
def read (x i : ℕ) := x / B^i % B

variable {x y k : ℕ}

theorem base_pos : 0 < B := by decide

theorem rad_pos (i : ℕ) : 0 < B^i := Nat.pow_pos base_pos

theorem small (x i : ℕ) : read x i < B := Nat.mod_lt _ base_pos

theorem above (h : x < B^k) {i : ℕ} (a : k ≤ i) : read x i = 0 := by
  have l := h.trans_le (Nat.pow_le_pow_right base_pos a)
  simp [read,Nat.div_eq_of_lt l]

@[simp] theorem read_zero (i : ℕ) : read 0 i = 0 := by simp [read]

theorem low_succ (x i : ℕ) : x % B^(i+1) = x % B^i + B^i * read x i :=
  Nat.mod_pow_succ

theorem le_all (h : ∀ i, read x i ≤ read y i) (k : ℕ) : x % B^k ≤ y % B^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [low_succ,low_succ]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (h k))

theorem le (h : ∀ i, read x i ≤ read y i) : x ≤ y := by
  have t := le_all h x
  rw [Nat.mod_eq_of_lt (Nat.lt_pow_self (by decide : 1 < B))] at t
  exact t.trans (Nat.mod_le _ _)

theorem ext (h : ∀ i, read x i = read y i) : x = y :=
  le_antisymm (le (fun i => (h i).le)) (le (fun i => (h i).ge))

private theorem lt_step {u v : ℕ} (lo : u < B^k) (hi : v < B) : u + B^k*v < B^(k+1) := by
  have a := Nat.mul_le_mul_left (B^k) (show v+1 ≤ B from hi)
  rw [Nat.mul_add,Nat.mul_one] at a
  rw [pow_succ]
  omega

theorem low_add (h : ∀ i, read x i + read y i < B) (k : ℕ) :
    (x+y) % B^k = x % B^k + y % B^k := by
  rw [Nat.add_mod]
  apply Nat.mod_eq_of_lt
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [low_succ,low_succ,add_add_add_comm,← Nat.mul_add]
    exact lt_step ih (h k)

theorem add (h : ∀ i, read x i + read y i < B) (i : ℕ) :
    read (x+y) i = read x i + read y i := by
  have a := low_add h (i+1)
  rw [low_succ,low_succ,low_succ,low_add h,add_add_add_comm (x%B^i) (B^i*read x i),
    ← Nat.mul_add] at a
  exact Nat.eq_of_mul_eq_mul_left (rad_pos i) (Nat.add_left_cancel a)

theorem low_sub (h : ∀ i, read y i ≤ read x i) (k : ℕ) :
    (x-y) % B^k = x % B^k - y % B^k := by
  have a := le h
  have b := le_all h k
  have g : x-y ≡ x % B^k - y % B^k [MOD B^k] := by
    apply Nat.ModEq.add_left_cancel (Nat.mod_modEq y (B^k)).symm
    rw [Nat.add_sub_of_le a,Nat.add_sub_of_le b]
    exact (Nat.mod_modEq _ _).symm
  exact ((Nat.mod_modEq _ _).trans g).eq_of_lt_of_lt (Nat.mod_lt _ (rad_pos k))
    ((Nat.sub_le _ _).trans_lt (Nat.mod_lt _ (rad_pos k)))

theorem sub (h : ∀ i, read y i ≤ read x i) (i : ℕ) :
    read (x-y) i = read x i - read y i := by
  have a := low_sub h (i+1)
  rw [low_succ,low_succ,low_succ,low_sub h] at a
  have u := le_all h i
  have v := Nat.mul_le_mul_left (B^i) (h i)
  apply Nat.eq_of_mul_eq_mul_left (rad_pos i)
  rw [Nat.mul_sub]
  omega

theorem low_mul (h : ∀ i, read x i * y < B) (k : ℕ) :
    (x*y) % B^k = (x % B^k)*y := by
  have a := ((Nat.mod_modEq x (B^k)).mul_right y).symm
  change (x*y) % B^k = (x % B^k * y) % B^k at a
  rw [a]
  clear a
  apply Nat.mod_eq_of_lt
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [low_succ,Nat.add_mul,Nat.mul_assoc]
    exact lt_step ih (h k)

theorem mul (h : ∀ i, read x i * y < B) (i : ℕ) :
    read (x*y) i = read x i * y := by
  have a := low_mul h (i+1)
  rw [low_succ,low_succ,low_mul h,Nat.add_mul,Nat.mul_assoc] at a
  exact Nat.eq_of_mul_eq_mul_left (rad_pos i) (Nat.add_left_cancel a)

theorem shl (h : ∀ i, read x i <<< y < B) (i : ℕ) :
    read (x <<< y) i = read x i <<< y := by
  simp only [Nat.shiftLeft_eq] at *
  exact mul h i

theorem bits (x i j : ℕ) :
    (read x i).testBit j = (decide (j < 128) && x.testBit (128*i+j)) := by
  rw [read,B,← Nat.pow_mul,Nat.testBit_mod_two_pow,← Nat.shiftRight_eq_div_pow,
    Nat.testBit_shiftRight]

@[simp] theorem read_and (x y i : ℕ) :
    read (x &&& y) i = read x i &&& read y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [bits,Nat.testBit_and]
  by_cases h : j < 128 <;> simp [h]

@[simp] theorem read_or (x y i : ℕ) :
    read (x ||| y) i = read x i ||| read y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [bits,Nat.testBit_or]
  by_cases h : j < 128 <;> simp [h]

@[simp] theorem read_xor (x y i : ℕ) :
    read (x ^^^ y) i = read x i ^^^ read y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [bits,Nat.testBit_xor]
  by_cases h : j < 128 <;> simp [h]

theorem shr_bit (x i j d : ℕ) (h : d+j < 128) :
    (read (x >>> d) i).testBit j = (read x i >>> d).testBit j := by
  have hj : j < 128 := by omega
  rw [bits,Nat.testBit_shiftRight,Nat.testBit_shiftRight,bits,
    show d+(128*i+j) = 128*i+(d+j) by omega]
  simp [hj,h]

end SquareFold.Lane
