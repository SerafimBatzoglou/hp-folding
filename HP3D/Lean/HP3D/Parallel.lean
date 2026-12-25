module

public import HP3D.Cross
public import HP3D.KernelCheck

/-! A kernel checker can handle 4096 unrelated inequalities at once.
The data are ordinary naturals. Every digit has thirteen bits. -/
@[expose] public section
namespace HP3D.Parallel

abbrev R : ℕ := 8192
def digit (x i : ℕ) := (x >>> (13*i)) % R

theorem dig (x i : ℕ) : digit x i = x / R^i % R := by
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem bit (x i k : ℕ) :
    (digit x i).testBit k = (decide (k < 13) && x.testBit (k + 13*i)) := by
  change ((x >>> (13*i)) % 2^13).testBit k = _
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.add_comm (13*i)]

theorem digit_and (x y i : ℕ) :
    digit (x &&& y) i = digit x i &&& digit y i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [bit,Nat.testBit_and,Nat.testBit_and,bit,bit]
  cases decide (k < 13) <;> simp

theorem flag (x i : ℕ) : x.testBit (12+13*i) = true ↔ 4096 ≤ digit x i := by
  have h := bit x i 12
  rw [show decide (12 < 13) = true by decide,Bool.true_and] at h
  rw [← h,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have : digit x i < 8192 := Nat.mod_lt _ (by decide)
  omega

/-- The prefix conditions guarantee no digit below i produces a carry. -/
theorem digit_add {x y i : ℕ} (h : ∀ j ≤ i, digit x j + digit y j < R) :
    digit (x+y) i = digit x i + digit y i := by
  have no (n : ℕ) (l : n ≤ i) : (x+y) / R^n = x / R^n + y / R^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have t := h n (by omega)
      rw [dig,dig] at t
      rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul,ih (by omega),Nat.add_div (by decide),
        ite_eq_right (not_le.mpr t),add_zero]
  rw [dig,no i le_rfl,Nat.add_mod,← dig,← dig,Nat.mod_eq_of_lt (h i le_rfl)]

def join (a b n : ℕ) := a + (b <<< (13*n))

theorem join_eq (a b n : ℕ) : join a b n = a + R^n * b := by
  rw [join,Nat.shiftLeft_eq,pow_mul,mul_comm b]
  rfl

theorem join_lt {a b n m : ℕ} (h : a < R^n) (k : b < R^m) :
    join a b n < R^(n+m) := by
  rw [join_eq,pow_add]
  calc
    _ < R^n + R^n * b := Nat.add_lt_add_right h _
    _ = R^n * (b+1) := by rw [Nat.mul_succ,add_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ k

theorem join_lo {a b n i : ℕ} (h : i < n) : digit (join a b n) i = digit a i := by
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n from h)
  rw [dig,dig,join_eq,e,show i+1+t = i+(1+t) by omega,pow_add,
    mul_assoc,Nat.add_mul_div_left _ _ (by positivity),pow_add,pow_one,mul_assoc,
    Nat.add_mul_mod_self_left]

theorem join_hi {a b n : ℕ} (h : a < R^n) (j : ℕ) :
    digit (join a b n) (n+j) = digit b j := by
  rw [dig,dig,join_eq,pow_add,← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h,zero_add]

def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => join (pack f n) (f n) n

theorem pack_spec {f : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, f j < R) :
    pack f n < R^n ∧ ∀ i < n, digit (pack f n) i = f i := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    obtain ⟨p,q⟩ := ih fun j l => h j (by omega)
    have b := h n (by omega)
    rw [pack]
    refine ⟨join_lt p (by simpa),?_⟩
    intro i t
    rcases Nat.lt_or_eq_of_le (show i ≤ n by omega) with r|rfl
    · rw [join_lo r,q i r]
    refine (join_hi (b:=f i) p 0).trans ?_
    rw [dig,pow_zero,Nat.div_one,Nat.mod_eq_of_lt b]

/-- Double a block of n digits k times. -/
def repeatBlock (x n : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 =>
    let t := repeatBlock x n k
    join t t (n*2^k)

theorem repeat_spec {x n : ℕ} (h : x < R^n) (k : ℕ) :
    repeatBlock x n k < R^(n*2^k) ∧
    ∀ i < n*2^k, digit (repeatBlock x n k) i = digit x (i % n) := by
  induction k with
  | zero =>
    simp only [repeatBlock,pow_zero,mul_one]
    exact ⟨h,fun i l => by rw [Nat.mod_eq_of_lt l]⟩
  | succ k ih =>
    rw [repeatBlock,show n*2^(k+1) = n*2^k + n*2^k by rw [pow_succ,← mul_assoc,mul_two]]
    refine ⟨join_lt ih.1 ih.1,?_⟩
    intro i l
    by_cases e : i < n*2^k
    · rw [join_lo e,ih.2 i e]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
    rw [join_hi ih.1,ih.2 j (by omega),add_comm (n*2^k) j,Nat.add_mul_mod_self_left]

def stripe (x : ℕ) := repeatBlock x 1 12

theorem stripe_spec {x i : ℕ} (h : x < R) (e : i < 4096) : digit (stripe x) i = x := by
  have l : x < R^1 := by simpa
  rw [stripe,(repeat_spec l 12).2 i e,Nat.mod_one,dig,pow_zero,Nat.div_one,Nat.mod_eq_of_lt h]

theorem masked {i : ℕ} (h : i < 4096) (x : ℕ) :
    digit (x &&& stripe 511) i = digit x i % 512 := by
  rw [digit_and,stripe_spec (by decide) h]
  exact Nat.and_two_pow_sub_one_eq_mod _ 9

end HP3D.Parallel
