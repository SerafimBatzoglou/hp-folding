module

public import CubicHP.StackRequest

/-! Realize nonnegative rationals by pairs of natural counters, normalizing only at output. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Ratios

def Fraction {U : Type} (x : U → Tape) (q : U → ℚ) : Prop :=
  ∃ a b : U → ℕ, Count id x a ∧ Count id x b ∧
    (∀ u, 0 < b u) ∧ ∀ u, q u = (a u : ℚ) / (b u : ℚ)

namespace Fraction
variable {U : Type} {x : U → Tape} {p q : U → ℚ}

theorem nat {n : U → ℕ} (a : Count id x n) :
    Fraction x (fun u => (n u : ℚ)) :=
  ⟨n,fun _ => 1,a,Count.const _ _ _,fun _ => Nat.zero_lt_one,fun _ => by simp⟩

theorem const (x : U → Tape) (a : ℕ) : Fraction x (fun _ => (a : ℚ)) :=
  nat (Count.const _ _ a)

theorem one (x : U → Tape) : Fraction x (fun _ => 1) := by simpa using const x 1

theorem nonneg (a : Fraction x p) (u : U) : 0 ≤ p u := by
  obtain ⟨n,d,_,_,_,e⟩ := a
  rw [e]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem floor (a : Fraction x p) : Count id x (fun u => ⌊p u⌋₊) := by
  obtain ⟨n,d,l,r,h,e⟩ := a
  apply (l.div r h).congr
  intro u
  rw [e,floor_div]

theorem add (hp : Fraction x p) (hq : Fraction x q) :
    Fraction x (fun u => p u + q u) := by
  obtain ⟨a,b,A,B,bp,e⟩ := hp
  obtain ⟨c,d,C,D,dp,f⟩ := hq
  refine ⟨_,_,(A.mul D).add (B.mul C), B.mul D, fun u => Nat.mul_pos (bp u) (dp u),?_⟩
  intro u
  dsimp only
  rw [e,f,div_add_div _ _ (Nat.cast_ne_zero.mpr (bp u).ne') (Nat.cast_ne_zero.mpr (dp u).ne')]
  simp

theorem sub (hp : Fraction x p) (hq : Fraction x q) (le : ∀ u, q u ≤ p u) :
    Fraction x (fun u => p u - q u) := by
  obtain ⟨a,b,A,B,bp,e⟩ := hp
  obtain ⟨c,d,C,D,dp,f⟩ := hq
  refine ⟨_,_,(A.mul D).sub (B.mul C),B.mul D,fun u => Nat.mul_pos (bp u) (dp u),?_⟩
  intro u
  have h := le u
  rw [e,f,div_le_div_iff₀ (Nat.cast_pos.mpr (dp u)) (Nat.cast_pos.mpr (bp u)),mul_comm] at h
  have l : b u*c u ≤ a u*d u := by exact_mod_cast h
  dsimp only
  rw [e,f,div_sub_div _ _ (Nat.cast_ne_zero.mpr (bp u).ne') (Nat.cast_ne_zero.mpr (dp u).ne'),
    Nat.cast_sub l]
  simp

theorem mul (hp : Fraction x p) (hq : Fraction x q) :
    Fraction x (fun u => p u * q u) := by
  obtain ⟨a,b,A,B,bp,e⟩ := hp
  obtain ⟨c,d,C,D,dp,f⟩ := hq
  refine ⟨_,_,A.mul C,B.mul D,fun u => Nat.mul_pos (bp u) (dp u),?_⟩
  intro u
  dsimp only
  rw [e,f,div_mul_div_comm]
  simp

theorem inv (hp : Fraction x p) (pos : ∀ u, 0 < p u) :
    Fraction x (fun u => (p u)⁻¹) := by
  obtain ⟨a,b,A,B,bp,e⟩ := hp
  refine ⟨b,a,B,A,?_,fun u => by dsimp only; rw [e,inv_div]⟩
  intro u
  have h := pos u
  rw [e,lt_div_iff₀ (Nat.cast_pos.mpr (bp u)),zero_mul] at h
  exact Nat.cast_pos.mp h

theorem div (hp : Fraction x p) (hq : Fraction x q) (pos : ∀ u, 0 < q u) :
    Fraction x (fun u => p u / q u) := by
  simpa only [div_eq_mul_inv] using hp.mul (hq.inv pos)

end Fraction

end CubicHP.Machine.Stack
