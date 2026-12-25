module
public import Ratio.Pack

/-! Ten-bit lanes for checking many coordinate inequalities with
one kernel reduction. Arithmetic is unsigned and exact. -/
@[expose] public section
namespace Ratio.Lanes

def get (x i : ℕ) := (x >>> (10*i)) % 2^10

theorem bound (x i : ℕ) : get x i < 1024 := Nat.mod_lt _ (by decide)

theorem test (x i b : ℕ) :
    (get x i).testBit b = (decide (b < 10) && x.testBit (10*i+b)) := by
  rw [get,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem get_and (x y i : ℕ) : get (x &&& y) i = get x i &&& get y i := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.testBit_and,test]
  cases decide (b < 10) <;> simp

theorem get_or (x y i : ℕ) : get (x ||| y) i = get x i ||| get y i := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.testBit_or,test]
  cases decide (b < 10) <;> simp

theorem get_xor (x y i : ℕ) : get (x ^^^ y) i = get x i ^^^ get y i := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.testBit_xor,test]
  cases decide (b < 10) <;> simp

theorem get_right (x d i : ℕ) : get (x >>> (10*d)) i = get x (d+i) := by
  rw [get,get,Nat.mul_add,Nat.shiftRight_add]

theorem get_left (x d i : ℕ) :
    get (x <<< (10*d)) i = if d ≤ i then get x (i-d) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [test,Nat.testBit_shiftLeft]
  by_cases h : d ≤ i
  · rw [ite_eq_left h,test,decide_eq_true (by omega : 10*i+b ≥ 10*d),Bool.true_and,
      show 10*i+b-10*d = 10*(i-d)+b by omega]
  rw [ite_eq_right h]
  by_cases e : b < 10
  · rw [decide_eq_false (by omega : ¬10*i+b ≥ 10*d)]
    simp
  · simp [e]

theorem next (x i : ℕ) : x >>> (10*(i+1)) = (x >>> (10*i)) / 1024 := by
  rw [Nat.mul_add,Nat.mul_one,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ 10]

theorem get_add {x y n : ℕ} (h : ∀ j < n, get x j + get y j < 1024)
    (i : ℕ) (hi : i < n) : get (x+y) i = get x i + get y i := by
  have shift (j : ℕ) (hj : j ≤ n) :
      (x+y) >>> (10*j) = (x >>> (10*j)) + (y >>> (10*j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [next,ih (by omega),next,next]
      have b := h j hj
      unfold get at b
      omega
  unfold get
  rw [shift i hi.le]
  have := h i hi
  unfold get at this
  omega

def unit (n : ℕ) := ((1 <<< (10*n))-1)/1023
def fill (n k : ℕ) := unit n * k

theorem unit_eq (n : ℕ) : (1 <<< (10*n)) = 1 + unit n * 1023 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unit,Nat.mul_add,Nat.mul_one,Nat.shiftLeft_add,Nat.shiftLeft_eq _ 10,ih]
    omega

theorem unit_succ (n : ℕ) : unit (n+1) = 1 + 1024*unit n := by
  rw [unit,Nat.mul_add,Nat.mul_one,Nat.shiftLeft_add,Nat.shiftLeft_eq _ 10,unit_eq]
  omega

theorem get_fill {k : ℕ} (h : k < 1024) (n i : ℕ) (hi : i < n) : get (fill n k) i = k := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [get,fill,unit_succ,add_mul,mul_assoc]
      simp only [Nat.mul_zero,Nat.shiftRight_zero]
      omega
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show i+1 = 1+i by omega,← get_right, Nat.shiftRight_eq_div_pow]
      have e : fill (n+1) k / 2^(10*1) = fill n k := by
        rw [fill,unit_succ,add_mul,mul_assoc,fill]
        omega
      rw [e,ih n (by omega)]

end Ratio.Lanes
