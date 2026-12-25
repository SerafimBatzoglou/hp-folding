module

public import SquareFold.RowInk

/-! A slot stores a starting position and a straight-run instruction.
The newest applicable instruction wins. -/
@[expose] public section
namespace SquareFold.Sweep.Code
open SquareHP

def base (n : ℕ) := (n+1)*(8*(3*n+1))

def key (t : Ink) :=
  t.below.toNat + 2*t.here.toNat + 4*t.right.toNat + 8*t.offset

def decode (x : ℕ) : Ink :=
  ⟨decide (x%2=1),decide (x/2%2=1),decide (x/4%2=1),x/8⟩

theorem decode_key (t : Ink) : decode (key t) = t := by
  obtain ⟨a,b,c,x⟩ := t
  cases a <;> cases b <;> cases c <;> simp [key,decode] <;> omega

theorem key_lt {t : Ink} {n : ℕ} (b : t.offset ≤ 3*n) : key t < 8*(3*n+1) := by
  obtain ⟨a,d,c,x⟩ := t
  cases a <;> cases d <;> cases c <;> simp [key] at * <;> omega

theorem pos (n : ℕ) : 0 < base n :=
  Nat.mul_pos (by omega) (by omega)

def run (n : ℕ) : ℕ → ℕ → ℕ → Ink
  | 0,_,_ => default
  | k+1,z,i =>
    let u := z % base n
    if u % (n+1) ≤ i then decode (u / (n+1)) else run n k (z / base n) i

def digit (n i : ℕ) (t : Ink) := i+(n+1)*key t
def push (n i : ℕ) (t : Ink) (z : ℕ) := digit n i t + base n*z

variable {n i k z : ℕ} {t : Ink}

theorem digit_lt (a : i ≤ n) (b : t.offset ≤ 3*n) : digit n i t < base n := by
  have := Nat.mul_le_mul_left (n+1) (show key t+1 ≤ 8*(3*n+1) from key_lt b)
  rw [Nat.mul_add,Nat.mul_one] at this
  unfold digit base
  omega

theorem push_lt (a : i ≤ n) (b : t.offset ≤ 3*n) (e : z < base n ^ k) :
    push n i t z < base n ^ (k+1) := by
  have d := digit_lt a b
  have := Nat.mul_le_mul_left (base n) (show z+1 ≤ base n ^ k from e)
  rw [Nat.mul_add,Nat.mul_one] at this
  rw [push,pow_succ,Nat.mul_comm (base n ^ k)]
  omega

theorem run_push (a : i ≤ n) (b : t.offset ≤ 3*n) (j : ℕ) :
    run n (k+1) (push n i t z) j = if i ≤ j then t else run n k z j := by
  have c : i < n+1 := by omega
  have e := digit_lt a b
  rw [run,push,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e,Nat.add_mul_div_left _ _ (pos n),
    Nat.div_eq_of_lt e,Nat.zero_add]
  simp only [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c,
    Nat.add_mul_div_left _ _ (Nat.succ_pos n),Nat.div_eq_of_lt c,Nat.zero_add,decode_key]

def row (w : Word) (K z : ℕ) : Row w :=
  fun i => (run w.length (2*K+1) z i.val).atIndex w.length i.val

def size (w : Word) (K : ℕ) := base w.length ^ (2*K+1)

end SquareFold.Sweep.Code
