module

public import SquareFold.LaneSelect

/-! Simultaneous Boolean operations. One bit per field records each result.
The comparison routines reserve bit 120 to detect the sign of a difference. -/
@[expose] public section
namespace SquareFold.Lane

def Flag (n x : ℕ) (f : ℕ → Bool) := View n x (fun i => (f i).toNat)

variable {n x y d : ℕ} {a b : ℕ → Bool} {f g : ℕ → ℕ}

namespace Flag

theorem view (p : Flag n x a) : View n x (fun i => (a i).toNat) := p

theorem true_view (n : ℕ) : Flag n (ones n) (fun _ => true) := one_view n

theorem false_view (n : ℕ) : Flag n 0 (fun _ => false) := View.zero n

theorem bit (p : View n x f) (h : d < 128) :
    Flag n (pick n x d) (fun i => (f i).testBit d) := pick_view p h

theorem all (p : Flag n (ones n) a) {i : ℕ} (h : i < n) : a i = true := by
  have t : (a i).toNat = 1 := (p.view.get h).symm.trans ((one_view n).get h)
  cases e : a i <;> simp [e] at t ⊢

theorem none (p : Flag n 0 a) {i : ℕ} (h : i < n) : a i = false := by
  have t : (a i).toNat = 0 := (p.view.get h).symm.trans (read_zero i)
  cases e : a i <;> simp [e] at t ⊢

theorem neg (p : Flag n x a) : Flag n (x ^^^ ones n) (fun i => !a i) := by
  apply (p.view.bxor (one_view n)).map
  intro i _
  dsimp only
  cases a i <;> rfl

theorem band (p : Flag n x a) (q : Flag n y b) :
    Flag n (x &&& y) (fun i => a i && b i) := by
  apply (p.view.band q.view).map
  intro i _
  dsimp only
  cases a i <;> cases b i <;> rfl

theorem bor (p : Flag n x a) (q : Flag n y b) :
    Flag n (x ||| y) (fun i => a i || b i) := by
  apply (p.view.bor q.view).map
  intro i _
  dsimp only
  cases a i <;> cases b i <;> rfl

theorem bxor (p : Flag n x a) (q : Flag n y b) :
    Flag n (x ^^^ y) (fun i => a i ^^ b i) := by
  apply (p.view.bxor q.view).map
  intro i _
  dsimp only
  cases a i <;> cases b i <;> rfl

end Flag

def high (n x : ℕ) := pick n x 120
def nonzero (n x : ℕ) := high n (x + broadcast n (T-1))
def ge (n x y : ℕ) := high n (x + (broadcast n T - y))
def gt (n x y : ℕ) := ge n x (y + ones n)

theorem high_bit {v : ℕ} (h : v < T+T) : v.testBit 120 = decide (T ≤ v) := by
  by_cases e : v < T
  · rw [Nat.testBit_lt_two_pow e,decide_eq_false e.not_ge]
  have t : v-T < T := by omega
  unfold T at t
  rw [← Nat.add_sub_of_le (by omega : T ≤ v),T,Nat.testBit_two_pow_add_eq,
    Nat.testBit_lt_two_pow t]
  simp

theorem high_flag (p : View n x f) (h : ∀ i, i < n → f i < T+T) :
    Flag n (high n x) (fun i => decide (T ≤ f i)) := by
  apply (pick_view p (by decide : 120 < 128)).map
  intro i hi
  rw [high_bit (h i hi)]

theorem nonzero_flag (p : View n x f) (h : ∀ i, i < n → f i ≤ T) :
    Flag n (nonzero n x) (fun i => decide (f i ≠ 0)) := by
  have e : T+T < B := by decide
  have t : 0 < T := by decide
  have lim (i : ℕ) (l : i < n) : f i+(T-1) < T+T := by have := h i l; omega
  have q := high_flag (p.plus (broadcast_view n (by decide : T-1 < B))
    (fun i l => (lim i l).trans e)) lim
  apply q.view.map
  intro i _
  simp only [show (T ≤ f i + (T-1)) ↔ (f i ≠ 0) by omega]

theorem ge_flag (p : View n x f) (q : View n y g)
    (l : ∀ i, i < n → f i < T) (u : ∀ i, i < n → g i ≤ T) :
    Flag n (ge n x y) (fun i => decide (g i ≤ f i)) := by
  have e : T+T < B := by decide
  have lim (i : ℕ) (a : i < n) : f i+(T-g i) < T+T := by have := l i a; omega
  have z := high_flag (p.plus ((broadcast_view n (by decide : T < B)).minus q u)
    (fun i a => (lim i a).trans e)) lim
  apply z.view.map
  intro i a
  have := u i a
  simp only [show (T ≤ f i + (T-g i)) ↔ (g i ≤ f i) by omega]

theorem gt_flag (p : View n x f) (q : View n y g)
    (l : ∀ i, i < n → f i < T) (u : ∀ i, i < n → g i < T) :
    Flag n (gt n x y) (fun i => decide (g i < f i)) := by
  have e : T < B := by decide
  have z := ge_flag p (q.plus (one_view n)
    (fun i a => Nat.lt_of_le_of_lt (u i a) e)) l u
  apply z.view.map
  intro i _
  simp only [Nat.succ_le_iff]

end SquareFold.Lane
