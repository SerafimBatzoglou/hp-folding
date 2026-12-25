module

public import SquareFold.LaneBatch

/-! Copy circles of different lengths in parallel. Every displacement
uses the six low bits in the corresponding field. -/
@[expose] public section
namespace SquareFold.Lane

variable {n x y z k : ℕ} {f g : ℕ → ℕ} {b : ℕ → Bool}

def keep (a x : ℕ) := (a*(B-1)) &&& x
def mux (n a x y : ℕ) := keep a x ||| keep (a ^^^ ones n) y

theorem keep_ok (p : Flag n z b) (q : View n x f) :
    View n (keep z x) (fun i => if b i then f i else 0) := by
  have h (i : ℕ) (_ : i < n) : (b i).toNat * (B-1) < B := by cases b i <;> decide
  apply ((p.view.times _ h).band q).map
  intro i hi
  cases b i with
  | false => simp
  | true =>
    change (1*(B-1) &&& f i) = f i
    rw [one_mul,Nat.and_comm,B,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (show f i < 2^128 from q.bound i hi)]

theorem mux_ok (p : Flag n z b) (q : View n x f) (r : View n y g) :
    View n (mux n z x y) (fun i => if b i then f i else g i) := by
  apply ((keep_ok p q).bor (keep_ok p.neg r)).map
  intro i _
  cases b i <;> simp

def stages (n x y : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 =>
    let a := stages n x y k
    mux n (pick n y k) (a <<< (2^k)) a

def roll (n x y : ℕ) := stages n x y 6

theorem shifted {a d u v : ℕ} (h : a < 2^u) (l : d ≤ v) : a <<< d < 2^(u+v) := by
  rw [Nat.shiftLeft_eq,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le h (Nat.pow_le_pow_right (by decide) l) (Nat.two_pow_pos _)

theorem low_next (x k : ℕ) :
    x % 2^(k+1) = if x.testBit k then x % 2^k + 2^k else x % 2^k := by
  rw [Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq]
  rcases (show x/2^k%2 = 0 ∨ x/2^k%2 = 1 by omega) with e|e <;> simp [e]

theorem stages_ok (p : View n x f) (q : View n y g) (lim : ∀ i, i < n → f i < 2^64)
    (b : k ≤ 6) : View n (stages n x y k) (fun i => f i <<< (g i%2^k)) := by
  induction k with
  | zero =>
    apply p.map
    intro i _
    simp [Nat.mod_one]
  | succ k ih =>
    have a := ih (by omega)
    have t (i : ℕ) (h : i < n) : (f i <<< (g i%2^k)) <<< (2^k) < B := by
      rw [← Nat.shiftLeft_add]
      have r := Nat.mod_lt (g i) (Nat.two_pow_pos k)
      have s : 2^k ≤ 32 := Nat.pow_le_pow_right (by decide) (show k ≤ 5 by omega)
      exact shifted (u := 64) (v := 64) (lim i h) (by omega)
    rw [stages]
    apply (mux_ok (Flag.bit q (by omega)) (a.shift _ t) a).map
    intro i _
    rw [low_next]
    cases (g i).testBit k <;> simp [Nat.shiftLeft_add]

theorem roll_ok (p : View n x f) (q : View n y g) (lim : ∀ i, i < n → f i < 2^64)
    (b : ∀ i, i < n → g i < 64) :
    View n (roll n x y) (fun i => f i <<< g i) := by
  apply (stages_ok p q lim (k := 6) le_rfl).map
  intro i h
  rw [Nat.mod_eq_of_lt (show g i < 2^6 from b i h)]

end SquareFold.Lane
