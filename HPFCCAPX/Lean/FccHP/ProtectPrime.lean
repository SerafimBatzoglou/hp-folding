module

public import FccHP.ProtectWitness
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.Nat.Log

/-! Executable field choice by bounded search. Reserve q blocks for
the inner code and use a prime between q/2 and q for evaluation. -/
@[expose] public section
namespace FccHP.Protect
variable {t n : ℕ}

def width (t : ℕ) := Nat.clog 2 t + 2
def half (t : ℕ) := 2^(Nat.clog 2 t+1)

theorem double (t : ℕ) : 2*half t = 2^width t := by
  unfold half width
  rw [pow_succ' 2 (Nat.clog 2 t+1)]

theorem width_bounds (h : 0 < t) : 4*t ≤ 2^width t ∧ 2^width t ≤ 8*t := by
  have lo := Nat.le_pow_clog (by decide : 1 < 2) t
  have hi : 2^Nat.clog 2 t ≤ 2*t := by
    cases eq : Nat.clog 2 t with
    | zero => rw [pow_zero]; omega
    | succ j =>
      have e : 2^j < t := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
      rw [pow_succ]
      omega
  rw [width,pow_add]
  omega

def search (n : ℕ) :=
  ((List.range (2*n+1)).find? (fun p => decide (n < p ∧ p.Prime))).getD 2

theorem search_ok (h : 0 < n) : (search n).Prime ∧ n < search n ∧ search n ≤ 2*n := by
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul n h.ne'
  unfold search
  cases eq : (List.range (2*n+1)).find? (fun p => decide (n < p ∧ p.Prime)) with
  | none =>
    have t := List.find?_eq_none.mp eq p (List.mem_range.mpr (by omega))
    exact False.elim (t (decide_eq_true ⟨lo,hp⟩))
  | some q =>
    have a := List.find?_some eq
    have m := List.mem_range.mp (List.mem_of_find?_eq_some eq)
    simp only [decide_eq_true_eq] at a
    exact ⟨a.2,a.1,Nat.le_of_lt_succ m⟩

def prime (t : ℕ) := search (half t)

theorem prime_info (t : ℕ) :
    (prime t).Prime ∧ half t < prime t ∧ prime t ≤ 2^width t := by
  rw [← double]
  exact search_ok (Nat.pow_pos (by decide))

theorem fits (h : 0 < t) : t+2*(2^width t/8) ≤ prime t := by
  have := double t
  have := (prime_info t).2.1
  have := (width_bounds h).1
  omega

end FccHP.Protect
