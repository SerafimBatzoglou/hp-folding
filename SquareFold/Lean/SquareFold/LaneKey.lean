module

public import SquareFold.LaneChoices

/-! Numeric intervals in the color order. The least significant ranks
are the unknown part of a projection. -/
@[expose] public section
namespace SquareFold.Lane
open Circle Circle.Orbit

variable {n m k t x y r i : ℕ} {c : Fin n → Bool} {g : Fin n → ℕ}

theorem first_bound (c : Fin n → Bool) (k : ℕ) : firstBits c k < 2^k := by
  induction k with
  | zero => simp [firstBits]
  | succ k ih =>
    rw [firstBits,pow_succ]
    split_ifs <;> omega

theorem first_read (c : Fin n → Bool) (a : Fin n) (h : a.val < k) :
    (firstBits c k).testBit a.val = c a := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [firstBits]
    by_cases e : a.val = k
    · subst k
      rw [dite_eq_left a.isLt]
      change (firstBits c a.val + (if c a then 2^a.val else 0)).testBit a.val = c a
      cases z : c a <;> simp [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow
        (first_bound c a.val)]
    have w : a.val < k := by omega
    split_ifs
    · rw [Nat.add_comm,Nat.testBit_two_pow_add_gt w,ih w]
    all_goals rw [Nat.add_zero,ih w]

theorem key_read (c : Fin n → Bool) (a : Fin n) : (key c).testBit a.val = c a :=
  first_read c a a.isLt

def word (n x : ℕ) := List.ofFn (color n x)
def weight (n x : ℕ) := (word n x).count true

theorem key_word (c : Fin n → Bool) : word n (key c) = List.ofFn c := by
  have q : color n (key c) = c := funext (key_read c)
  rw [word,q]

theorem weight_valid (v : valid m 0 c g) : weight n (key c) = m := by
  rw [weight,key_word,← List.take_length (l := List.ofFn c)]
  simp only [List.length_ofFn]
  rw [take_count c le_rfl]
  simpa only [Partial.remaining,Fin.isLt,true_and] using v.2.1

theorem word_drop (_h : k ≤ n) (x : ℕ) :
    (word n x).drop k = word (n-k) (x / 2^k) := by
  apply List.ext_getElem (by simp [word])
  intro j a b
  simp only [word,color,List.getElem_drop,List.getElem_ofFn,Nat.testBit_div_two_pow]
  rw [Nat.add_comm k]

def lower (k x : ℕ) := x <<< k
def upper (k x : ℕ) := (x+1) <<< k

theorem member (a : lower k x ≤ y) (b : y < upper k x) : y / 2^k = x := by
  rw [lower,Nat.shiftLeft_eq] at a
  rw [upper,Nat.shiftLeft_eq] at b
  exact Nat.div_eq_of_lt_le a b

theorem known (a : lower k x ≤ key c) (b : key c < upper k x) (h : k ≤ n) :
    (List.ofFn c).drop k = word (n-k) x := by
  rw [← key_word,word_drop h,member a b]

theorem counts (v : valid m 0 c g) (a : lower k x ≤ key c) (b : key c < upper k x)
    (h : k ≤ n) :
    let s := (List.ofFn c).take k
    s.count true + weight (n-k) x = m ∧ s.count false + s.count true = k := by
  dsimp only
  have tot := weight_valid v
  rw [weight,key_word,← List.take_append_drop k (List.ofFn c),List.count_append,known a b h] at tot
  have eq := bool_counts ((List.ofFn c).take k)
  rw [List.length_take,List.length_ofFn,min_eq_left h] at eq
  exact ⟨tot,by omega⟩

def Range (m t x y : ℕ) := ∀ (c : Fin (2*m) → Bool) (g : Fin (2*m) → ℕ),
  valid m 0 c g → Least c → x ≤ key c → key c < y → HitTarget t g

theorem Range.join (b : ℕ) (a : Range m t x b) (c : Range m t b y) : Range m t x y := by
  intro col gap v can l u
  by_cases e : key col < b
  · exact a col gap v can l e
  exact c col gap v can (Nat.le_of_not_lt e) u

theorem Range.enough (h : Range m t 0 (2^(2*m))) : AtScore m t := by
  intro n col gap v
  have e : n = 2*m := v.1
  subst n
  apply least_score _ v
  intro c g val can
  exact h c g val can (Nat.zero_le _) (first_bound _ _)

end SquareFold.Lane
