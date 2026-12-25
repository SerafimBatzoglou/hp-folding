module

public import HP3D.RunComparison

/-! Packed signed linear computations. Arithmetic on a single integer evaluates all lanes. The high bit in each biased digit tests the sign after a separate magnitude proof. -/
@[expose] public section
namespace HP3D.Wide
open Finset

def base (k : ℕ) := 2^(k+1)
def bias (k : ℕ) := 2^k

def pack (k : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack k f n + (f n <<< ((k+1)*n))

def digit (k x i : ℕ) := (x >>> ((k+1)*i)) % base k

variable {k n i : ℕ} {f : ℕ → ℕ}

theorem digit_div (k x i : ℕ) : digit k x i = x / base k ^ i % base k := by
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem pack_succ (k : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack k f (n+1) = pack k f n + base k ^ n * f n := by
  rw [pack,Nat.shiftLeft_eq,pow_mul,mul_comm (f n)]
  rfl

theorem pos (k : ℕ) : 0 < base k := Nat.pow_pos (by decide)

theorem fits (bound : ∀ j < n, f j < base k) :
    pack k f n < base k ^ n ∧ ∀ i < n, digit k (pack k f n) i = f i := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    obtain ⟨p,q⟩ := ih fun j h => bound j (by omega)
    have a := bound n (by omega)
    have b := pos k
    rw [pack_succ]
    constructor
    · calc
        _ < base k ^ n + base k ^ n * f n := Nat.add_lt_add_right p _
        _ = base k ^ n * (f n+1) := by rw [Nat.mul_succ,add_comm]
        _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_left _ a
    intro i h
    rw [digit_div]
    rcases Nat.lt_or_eq_of_le (show i ≤ n by omega) with u|rfl
    · rw [← q i u,digit_div]
      obtain ⟨t,w⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n from u)
      rw [show base k ^ n = base k ^ i * (base k * base k ^ t) by
        rw [← mul_assoc,← pow_succ,← pow_add,← w],mul_assoc,
        Nat.add_mul_div_left _ _ (by positivity),mul_assoc,Nat.add_mul_mod_self_left]
    rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt p,zero_add,
      Nat.mod_eq_of_lt a]

theorem flag (k x i : ℕ) :
    x.testBit (k+(k+1)*i) = true ↔ bias k ≤ digit k x i := by
  have e : (digit k x i).testBit k = x.testBit (k+(k+1)*i) := by
    rw [digit,base,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      decide_eq_true (Nat.lt_succ_self k),Bool.true_and,add_comm ((k+1)*i)]
  have h : digit k x i < 2^k*2 := by
    rw [← pow_succ]
    exact Nat.mod_lt _ (pos k)
  rw [← e,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,bias]
  have w : digit k x i / 2^k < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by rwa [mul_comm])
  rw [Nat.mod_eq_of_lt w,show (digit k x i / 2^k = 1) = (1 ≤ digit k x i / 2^k)
    by apply propext; omega,Nat.le_div_iff_mul_le (by positivity),one_mul]

def marker (k : ℕ) := pack k (fun _ => bias k)

theorem marked (h : i < n) : (marker k n).testBit (k+(k+1)*i) = true := by
  have b (j : ℕ) (_ : j < n) : bias k < base k := by
    unfold base bias
    rw [pow_succ]
    have := Nat.pow_pos (n:=k) (show 0 < 2 by decide)
    omega
  rw [flag,marker]
  exact ((fits (f:=fun _ => bias k) b).2 i h).ge

def encode (k n : ℕ) (u : ℕ → ℤ) :=
  ∑ j ∈ range n, (base k : ℤ)^j * u j

theorem pack_eq (k n : ℕ) (f : ℕ → ℕ) :
    (pack k f n : ℤ) = encode k n (fun j => f j) := by
  induction n with
  | zero => simp [pack,encode]
  | succ n ih =>
    rw [pack_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ih,encode,encode,sum_range_succ]

def passes (k n : ℕ) (v : ℤ) :=
  let m := marker k n
  decide (((m+v).toNat &&& m) = m)

theorem sound {u : ℕ → ℤ} (mag : ∀ j < n, |u j| < (bias k:ℤ))
    (test : passes k n (encode k n u) = true) (h : i < n) : 0 ≤ u i := by
  let f := fun j => ((bias k:ℤ) + u j).toNat
  have eq (j : ℕ) (e : j < n) : (f j:ℤ) = (bias k:ℤ) + u j := by
    apply Int.toNat_of_nonneg
    have := (abs_lt.mp (mag j e)).1
    omega
  have s : (pack k f n:ℤ) = marker k n + encode k n u := by
    rw [marker,pack_eq,pack_eq,encode,encode,encode,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [eq j (mem_range.mp hj),mul_add]
  have good (j : ℕ) (e : j < n) : f j < base k := by
    have := (abs_lt.mp (mag j e)).2
    have := eq j e
    rw [base,pow_succ]
    unfold bias at *
    omega
  simp only [passes,decide_eq_true_eq,← s,Int.toNat_natCast] at test
  have a := congrArg (fun x : ℕ => x.testBit (k+(k+1)*i)) test
  simp only [Nat.testBit_and,marked h,Bool.and_true] at a
  have c := (flag k _ i).mp a
  rw [(fits good).2 i h] at c
  have := eq i h
  omega

end HP3D.Wide
