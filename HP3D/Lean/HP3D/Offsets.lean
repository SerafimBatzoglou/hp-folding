module

public import HP3D.Lineup

/-! Independent shifts of the sequence index on every row.
Abscissas are signed. The division formulas implement the two
parity choices for a turn or a left seam. -/
@[expose] public section
namespace HP3D.Lower
open Grid FccHP Finset

structure Slide where
  N : ℕ
  w : ℕ
  t : ℕ
  pos : 0 < N
  wide : 2*t+6 ≤ w
  d : ℕ → ℤ
  bound : ∀ k, 0 ≤ d k ∧ d k < t

namespace Slide
variable (s : Slide)

def last := 2*s.N - 1
def len := 2*s.w*s.N

def color (k : ℕ) : ℤ := ((k+k/2)%2 : ℕ)
def level (k : ℕ) : ℤ := (k/2 : ℕ)

theorem face (k : ℕ) : color k = 0 ∨ color k = 1 := by unfold color; omega
theorem face_next (k : ℕ) (e : k%2 = 0) : color (k+1) = 1-color k := by
  unfold color; omega
theorem face_same (k : ℕ) (e : k%2 ≠ 0) : color (k+1) = color k := by
  unfold color; omega

theorem unique {k l : ℕ} (a : color k = color l) (b : level k = level l) : k = l := by
  unfold color at a; unfold level at b; omega

theorem last_odd : s.last%2 ≠ 0 := by
  have := s.pos
  unfold last; omega

theorem last_level : level s.last + 1 = s.N := by
  have := s.pos
  unfold level last; omega

theorem exists_row {z y : ℤ} (hz : 0 ≤ z) (b : z < s.N) (hy : y = 0 ∨ y = 1) :
    ∃ k ≤ s.last, level k = z ∧ color k = y := by
  by_cases h : color (2*z.toNat) = y
  · exact ⟨2*z.toNat,by unfold last; omega,by unfold level; omega,h⟩
  have := face (2*z.toNat)
  refine ⟨2*z.toNat+1,by unfold last; omega,by unfold level; omega,?_⟩
  rw [face_next _ (by omega)]; omega

def enter (k : ℕ) : ℤ :=
  if k%2 = 0 then
    if k = 0 then -s.d k else (s.d (k-1)-s.d k)/2
  else (s.w:ℤ)-1+(s.d k-s.d (k-1)+color (k-1))/2

def leave (k : ℕ) : ℤ :=
  if k%2 = 0 then (s.w:ℤ)-1+(s.d (k+1)-s.d k+1-color k)/2
  else if k = s.last then s.d k else (s.d k-s.d (k+1)+1)/2

def atX (k : ℕ) (x : ℤ) : ℤ :=
  (s.w:ℤ)*k + (if k%2 = 0 then x else (s.w:ℤ)-1-x) + s.d k

theorem extent (k : ℕ) :
    let l := if k%2 = 0 then s.enter k else s.leave k
    let r := if k%2 = 0 then s.leave k else s.enter k
    (-(s.t:ℤ)) ≤ l ∧ l ≤ s.t ∧ (s.w:ℤ)-s.t-1 ≤ r ∧ r ≤ (s.w:ℤ)+s.t-1 := by
  have := s.bound k
  have := s.bound (k+1)
  have := s.bound (k-1)
  have := face k
  have := face (k-1)
  simp only [enter,leave]
  split <;> split <;> omega

theorem ordered (k : ℕ) :
    if k%2 = 0 then s.enter k < s.leave k else s.leave k < s.enter k := by
  have h := s.extent k
  have := s.wide
  split <;> split at h <;> omega

theorem turn_ok (k : ℕ) (e : k%2 = 0) :
    aligns (s.leave k) (s.enter (k+1)) (color k) (color (k+1)) := by
  have h := face k
  rw [face_next _ e,enter,leave,ite_eq_left e,ite_eq_right (by omega : (k+1)%2 ≠ 0),
    Nat.add_sub_cancel]
  unfold aligns
  omega

theorem seam_ok {k : ℕ} (b : k < s.last) (e : k%2 ≠ 0) :
    s.enter (k+1) = s.leave k ∨ s.enter (k+1) = s.leave k-1 := by
  rw [enter,leave,ite_eq_right e,ite_eq_right b.ne,ite_eq_left (by omega : (k+1)%2 = 0),
    ite_eq_right (by omega : k+1 ≠ 0),Nat.add_sub_cancel]
  omega

theorem consecutive {k : ℕ} (b : k < s.last) :
    s.atX (k+1) (s.enter (k+1)) = s.atX k (s.leave k) + 1 := by
  simp only [atX,enter,leave,Nat.cast_add,Nat.cast_one,mul_add,mul_one,
    Nat.add_sub_cancel,ite_eq_right b.ne,ite_eq_right (Nat.succ_ne_zero k)]
  have := face k
  by_cases e : k%2 = 0
  · rw [ite_eq_right (by omega : (k+1)%2 ≠ 0),ite_eq_left e]
    simp only [ite_eq_right (by omega : (k+1)%2 ≠ 0),ite_eq_left e]; omega
  rw [ite_eq_left (by omega : (k+1)%2 = 0),ite_eq_right e]
  simp only [ite_eq_left (by omega : (k+1)%2 = 0),ite_eq_right e]; omega

theorem first_eq : s.atX 0 (s.enter 0) = 0 := by simp [atX,enter]

theorem last_eq : s.atX s.last (s.leave s.last) + 1 = s.len := by
  have e : s.last+1 = 2*s.N := by have := s.pos; unfold last; omega
  have l : (s.w:ℤ)*(s.last+1) = s.len := by
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,e,len]; push_cast; ring
  rw [atX,leave,ite_eq_right s.last_odd,ite_eq_right s.last_odd,ite_eq_left rfl]
  rw [mul_add,mul_one] at l; omega

end Slide
end HP3D.Lower
