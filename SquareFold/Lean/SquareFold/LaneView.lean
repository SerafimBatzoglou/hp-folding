module

public import SquareFold.Lane

/-! Arithmetic on a finite family of lanes. The zero extension is used to
rule out a borrow even at the most significant field. -/
@[expose] public section
namespace SquareFold.Lane

def View (n x : ℕ) (f : ℕ → ℕ) := ∀ i, read x i = if i < n then f i else 0

variable {x y n d : ℕ} {f g : ℕ → ℕ}

namespace View

theorem get (p : View n x f) {i : ℕ} (h : i < n) : read x i = f i := by
  rw [p i,ite_eq_left h]

theorem raw (h : x < B^n) : View n x (read x) := by
  intro i
  split
  · rfl
  exact above h (by omega)

theorem zero (n : ℕ) : View n 0 (fun _ => 0) := by intro i; simp

theorem map (p : View n x f) (h : ∀ i, i < n → f i = g i) : View n x g := by
  intro i
  rw [p i]
  split
  · apply h; assumption
  rfl

theorem bound (p : View n x f) (i : ℕ) (h : i < n) : f i < B :=
  p.get h ▸ small x i

theorem plus (p : View n x f) (q : View n y g) (h : ∀ i, i < n → f i+g i < B) :
    View n (x+y) (fun i => f i+g i) := by
  have a : ∀ i, read x i + read y i < B := by
    intro i
    rw [p i,q i]
    split
    · apply h; assumption
    exact base_pos
  intro i
  rw [add a,p i,q i]
  split <;> rfl

theorem minus (p : View n x f) (q : View n y g) (h : ∀ i, i < n → g i ≤ f i) :
    View n (x-y) (fun i => f i-g i) := by
  have a : ∀ i, read y i ≤ read x i := by
    intro i
    rw [p i,q i]
    split
    · apply h; assumption
    exact le_rfl
  intro i
  rw [sub a,p i,q i]
  split <;> rfl

theorem times (p : View n x f) (d : ℕ) (h : ∀ i, i < n → f i * d < B) :
    View n (x*d) (fun i => f i*d) := by
  have a : ∀ i, read x i * d < B := by
    intro i
    rw [p i]
    split
    · apply h; assumption
    simpa only [Nat.zero_mul] using base_pos
  intro i
  rw [mul a,p i]
  split
  · rfl
  exact Nat.zero_mul _

theorem shift (p : View n x f) (d : ℕ) (h : ∀ i, i < n → f i <<< d < B) :
    View n (x <<< d) (fun i => f i <<< d) := by
  simp only [Nat.shiftLeft_eq] at *
  exact p.times _ h

theorem band (p : View n x f) (q : View n y g) :
    View n (x &&& y) (fun i => f i &&& g i) := by
  intro i
  rw [read_and,p i,q i]
  split <;> rfl

theorem bor (p : View n x f) (q : View n y g) :
    View n (x ||| y) (fun i => f i ||| g i) := by
  intro i
  rw [read_or,p i,q i]
  split <;> rfl

theorem bxor (p : View n x f) (q : View n y g) :
    View n (x ^^^ y) (fun i => f i ^^^ g i) := by
  intro i
  rw [read_xor,p i,q i]
  split <;> rfl

theorem mask_shr (p : View n x f) (q : View n y g)
    (h : ∀ i, i < n → g i < 2^(128-d)) :
    View n ((x >>> d) &&& y) (fun i => (f i >>> d) &&& g i) := by
  intro i
  rw [read_and,q i]
  split
  · rename_i a
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.testBit_and]
    by_cases w : d+j < 128
    · rw [shr_bit _ _ _ _ w,p.get a]
    have e := (h i a).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 128-d ≤ j))
    simp [Nat.testBit_lt_two_pow e]
  exact Nat.and_zero _

end View

def ones (n : ℕ) := ((1 <<< (128*n))-1) / (B-1)

private theorem geo (n : ℕ) : ∃ t, (B-1)*t + 1 = B^n := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨t,h⟩ := ih
    refine ⟨B*t+1,?_⟩
    rw [pow_succ',← h,Nat.mul_add,Nat.mul_left_comm (B-1) B t,Nat.mul_add]
    have := base_pos
    omega

private theorem geom (n : ℕ) : (B-1)*ones n + 1 = B^n := by
  obtain ⟨t,h⟩ := geo n
  have a : (1:ℕ) <<< (128*n) = B^n := by
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul]; rfl
  rw [ones,a,← h,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < B-1)]

theorem ones_succ (n : ℕ) : ones (n+1) = B*ones n + 1 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < B-1)
  have h := geom (n+1)
  rw [pow_succ',← geom n,Nat.mul_add] at h
  rw [Nat.mul_add,Nat.mul_left_comm (B-1) B]
  have := base_pos
  omega

theorem one_view (n : ℕ) : View n (ones n) (fun _ => 1) := by
  intro i
  induction n generalizing i with
  | zero =>
    have z : ones 0 = 0 := by decide
    simp [z]
  | succ n ih =>
    rw [ones_succ]
    cases i with
    | zero =>
      rw [read,pow_zero,Nat.div_one,Nat.mul_add_mod,Nat.mod_eq_of_lt (by decide : 1 < B)]
      simp
    | succ i =>
      rw [read,pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_add_div base_pos,
        Nat.div_eq_of_lt (by decide : 1 < B),Nat.add_zero]
      simpa only [Nat.succ_lt_succ_iff,read] using ih i

def broadcast (n d : ℕ) := ones n * d

theorem broadcast_view (n : ℕ) (h : d < B) :
    View n (broadcast n d) (fun _ => d) := by
  apply ((one_view n).times d (fun _ _ => by simpa using h)).map
  simp

def pick (n x d : ℕ) := (x >>> d) &&& ones n

theorem pick_view (p : View n x f) (h : d < 128) :
    View n (pick n x d) (fun i => ((f i).testBit d).toNat) := by
  apply (p.mask_shr (d := d) (one_view n) (fun _ _ => by
    change 2^0 < 2^(128-d)
    exact Nat.pow_lt_pow_right (by decide) (by omega))).map
  intro i _
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq]
  rcases (show f i / 2 ^ d % 2 = 0 ∨ f i / 2 ^ d % 2 = 1 by omega) with e|e <;> rw [e] <;> decide

end SquareFold.Lane
