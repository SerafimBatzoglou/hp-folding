module

public import SquareFold.LaneCover

/-! Interpret bit zero of each field as a decision. Explicit upper bounds
on candidate gap masks are checked before any low-bit extraction. -/
@[expose] public section
namespace SquareFold.Lane

def on (x i : ℕ) := (read x i).testBit 0 = true

variable {n x y i d t k c s l w u v : ℕ} {a : ℕ → Bool}

@[simp] theorem on_and : on (x &&& y) i ↔ on x i ∧ on y i := by
  simp [on]

@[simp] theorem on_or : on (x ||| y) i ↔ on x i ∨ on y i := by
  simp [on]

@[simp] theorem off_zero : ¬on 0 i := by simp [on]

theorem invert (hi : i < n) : on (x ^^^ ones n) i ↔ ¬on x i := by
  rw [on,on,read_xor,(one_view n).get hi,Nat.testBit_xor]
  cases (read x i).testBit 0 <;> decide

theorem Flag.iff_on (p : Flag n x a) (h : i < n) : on x i ↔ a i = true := by
  rw [on,p.view.get h]
  cases a i <;> decide

theorem fit64 (h : fits n 64 x = true) : Narrow n x (read x) := by
  obtain ⟨a,b⟩ := fit_fields (by decide) h
  exact ⟨a,fun i hi => (b i hi).trans (by decide : 2^64 < R)⟩

theorem power_small (h : fits n 6 k = true) :
    Narrow n (power n k) (fun i => 2^(read k i)) := by
  refine ⟨lengths h,fun i hi => ?_⟩
  have b : read k i < 64 := (fit_fields (by decide) h).2 i hi
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show read k i < 116 by omega)

def below (n k x : ℕ) := gt n (power n k) x

def pivot (n k x : ℕ) :=
  below n k x &&& (nonzero n (pop n x) ^^^ ones n)

theorem below_iff (hk : fits n 6 k = true) (hx : fits n 64 x = true) (h : i < n) :
    on (below n k x) i ↔ read x i < 2^(read k i) := by
  exact ((power_small hk).later (fit64 hx)).iff_on h |>.trans (iff_of_eq decide_eq_true_eq)

theorem pivot_ok (hk : fits n 6 k = true) (hx : fits n 64 x = true) (h : i < n)
    (e : on (pivot n k x) i) : read x i < 2^(read k i) ∧ Atom (read x i) := by
  rw [pivot,on_and,invert h,below_iff hk hx h,(fit64 hx).pop_ok.active.iff_on h,
    decide_eq_true_eq] at e
  refine ⟨e.1,?_⟩
  by_cases z : read x i = 0
  · exact .inl z
  obtain ⟨r,_,eq⟩ := first_pow z ((fit64 hx).bound i h)
  have l := first_le (read x i)
  have u := not_not.mp e.2
  unfold tail at u
  exact .inr ⟨r,by omega⟩

theorem nonzero_iff (hx : fits n 64 x = true) (h : i < n) :
    on (nonzero n x) i ↔ read x i ≠ 0 :=
  ((fit64 hx).active.iff_on h).trans (iff_of_eq decide_eq_true_eq)

theorem test_bit (hd : d ≤ 128) (hT : t ≤ T) (hi : i < n)
    (ok : on (test n d t k c s l w u v) i) :
    read (test n d t k c s l w u v) i = 1 := by
  have nz : read (test n d t k c s l w u v) i ≠ 0 := by
    intro e
    rw [on,e] at ok
    contradiction
  refine le_antisymm ?_ (Nat.pos_of_ne_zero nz)
  rw [test]
  split
  · rw [read_and]
    exact Nat.and_le_right.trans (result_le hd hT hi)
  simp

end SquareFold.Lane
