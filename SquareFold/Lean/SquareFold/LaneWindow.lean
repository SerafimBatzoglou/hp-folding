module

public import SquareFold.LaneWeight

/-! Each row describes a half-open interval. The boundary checks
guarantee that every column fits the claimed square order size. -/
@[expose] public section
namespace SquareFold.Lane

def everyBit (n x : ℕ) := (x &&& ones n) == ones n

theorem everyBit.get {n x i : ℕ} (p : everyBit n x) (hi : i < n) : on x i := by
  have h : on (ones n) i := (Flag.true_view n).iff_on hi |>.mpr rfl
  exact (on_and.mp (show on (x &&& ones n) i by rw [beq_iff_eq.mp p]; exact h)).1

structure Window where
  k : ℕ
  x : ℕ

namespace Window
variable {w : Window} {m n i : ℕ}

def start (w : Window) (n : ℕ) := roll n w.x w.k
def stop (w : Window) (n : ℕ) := w.start n + power n w.k
def highEnd (w : Window) (n : ℕ) := w.stop n - ones n

def check (w : Window) (n m : ℕ) :=
  fits n 6 w.k && fits n 64 w.x && everyBit n (nonzero n w.k) &&
    fits n (2*m) (w.highEnd n)

def lo (w : Window) (i : ℕ) := lower (read w.k i) (read w.x i)
def hi (w : Window) (i : ℕ) := upper (read w.k i) (read w.x i)

structure Good (w : Window) (n m : ℕ) : Prop where
  small : 2*m ≤ 56
  width : Bounded n w.k (read w.k) 63
  suffix : Bounded n w.x (read w.x) (2^64-1)
  positive : ∀ i, i < n → 1 ≤ read w.k i
  size : ∀ i, i < n → read w.k i ≤ 2*m
  lowerView : Bounded n (w.start n) w.lo (2^(2*m)-1)
  upperView : View n (w.stop n) w.hi
  highView : Bounded n (w.highEnd n) (fun i => w.hi i-1) (2^(2*m)-1)

theorem good (small : 2*m ≤ 56) (ok : w.check n m) : w.Good n m := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := ok
  have k := Bounded.six a
  obtain ⟨x,xl⟩ := fit_fields (by decide) b
  have v : View n (w.start n) w.lo := roll_ok x k.view xl (fun j hj => Nat.lt_succ_of_le (k.bound j hj))
  have t : View n (w.stop n) w.hi := by
    have l (j : ℕ) (hj : j < n) : w.lo j + 2^(read w.k j) < B := by
      have h : w.lo j < 2^(64+63) := shifted (xl j hj) (k.bound j hj)
      have q := Nat.pow_le_pow_right (by decide : 0 < 2) (k.bound j hj)
      unfold B; omega
    apply (v.plus (lengths a) l).map
    intro j _
    simp [lo,lower,hi,upper,Nat.shiftLeft_eq,Nat.add_mul]
  have cmp (j : ℕ) : w.lo j + 2^(read w.k j) = w.hi j := by
    simp [lo,lower,hi,upper,Nat.shiftLeft_eq,Nat.add_mul]
  have r : View n (w.highEnd n) (fun j => w.hi j-1) :=
    t.minus (one_view n) (fun j _ => by rw [← cmp]; have := Nat.two_pow_pos (read w.k j); omega)
  have h (j : ℕ) (hj : j < n) : w.hi j-1 ≤ 2^(2*m)-1 := by
    have l := (fit_fields (by omega) d).2 j hj
    rw [r.get hj] at l; omega
  have stopBound (j : ℕ) (hj : j < n) : w.hi j ≤ 2^(2*m) := by
    have := Nat.two_pow_pos (2*m)
    have := h j hj
    omega
  refine ⟨small,k,⟨x,fun j hj => by have := xl j hj; omega⟩,?_,?_,⟨v,?_⟩,t,⟨r,h⟩⟩
  · intro j hj
    exact Nat.pos_of_ne_zero ((k.nz hj).mp (everyBit.get c hj))
  · intro j hj
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) bad
    have := stopBound j hj
    have := cmp j
    omega
  intro j hj
  have := Nat.two_pow_pos (read w.k j)
  have := stopBound j hj
  have := cmp j
  omega

namespace Good

theorem suffixSize (p : w.Good n m) (u : i < n) :
    read w.x i < 2^(2*m-read w.k i) := by
  have e := p.lowerView.bound i u
  have l : w.lo i < 2^(2*m) := by have := Nat.two_pow_pos (2*m); omega
  apply Nat.lt_of_mul_lt_mul_right (a := 2^(read w.k i))
  rw [← pow_add,Nat.sub_add_cancel (p.size i u)]
  rwa [lo,lower,Nat.shiftLeft_eq] at l

theorem count (p : w.Good n m) :
    Bounded n (weights n w.x 56) (fun i => weight (2*m-read w.k i) (read w.x i)) 56 := by
  have h := weights_ok p.suffix.view (by decide : 56 ≤ 128)
  exact ⟨h.view.map (fun j hj => weight_pad ((Nat.sub_le ..).trans p.small) (p.suffixSize hj)),
    fun j _ => (weight_bound _ _).trans ((Nat.sub_le ..).trans p.small)⟩

theorem rest (p : w.Good n m) :
    Bounded n (broadcast n (2*m)-w.k) (fun i => 2*m-read w.k i) 56 :=
  (Bounded.const n p.small).minus p.width p.size

end Good
end Window
end SquareFold.Lane
