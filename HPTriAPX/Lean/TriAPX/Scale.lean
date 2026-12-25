module
public import TriAPX.Hex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Sqrt

/-! Section 3 scale and exact isoperimetric deficit with integer
coefficients. No divisions by three or twelve in the identity. -/
@[expose] public section
namespace TriAPX
open Finset

def capacity (s : ℤ) := s^2 + 6*s + 12

theorem capacity_mono {s t : ℤ} (hs : 0 ≤ s) (st : s ≤ t) :
    capacity s ≤ capacity t := by
  unfold capacity
  linarith only [st,(sq_le_sq₀ hs (hs.trans st)).mpr st]

theorem Hex.Valid.identity {B : Hex} (t : B.Valid) :
    12 * (B.sites.card : ℤ) + 2*((B.u-B.v)^2 + (B.v-B.w)^2 + (B.w-B.u)^2) +
      3*(B.cut₁-B.cut₂)^2 = capacity B.total := by
  have p := t.area
  unfold capacity total
  have e : B.w = B.u+B.v-B.cut₁-B.cut₂ := by have := B.widths; omega
  rw [e]
  linarith only [p]

def ceilRoot (a : ℤ) := ((a-1).toNat.sqrt : ℤ)+1

structure Scale (E R d : ℤ) : Prop where
  minimum : 10 ≤ E
  large : 10^18*E ≤ R
  positive : 0 < d
  upper : E*R ≤ d^2
  lower : (d-1)^2 < E*R

namespace Scale
variable {E R d : ℤ}

theorem of_size (he : 10 ≤ E) (hr : 10^18*E ≤ R) :
    Scale E R (ceilRoot (E*R)) := by
  have x : 1 ≤ E*R := by
    have t : 0 < R := by omega
    exact Int.mul_pos (by omega) t
  let a := (E*R-1).toNat
  have h := Nat.lt_succ_sqrt' a
  have k := Nat.sqrt_le a
  have eq : (a : ℤ) = E*R-1 := Int.toNat_of_nonneg (by omega)
  have p := Int.ofNat_lt.mpr h
  have q := Int.ofNat_le.mpr k
  rw [Int.natCast_pow,Int.natCast_succ,eq] at p
  rw [Int.natCast_mul,eq] at q
  change Scale E R ((a.sqrt : ℤ)+1)
  refine ⟨he,hr,by omega,by omega,?_⟩
  rw [add_sub_cancel_right,pow_two]
  omega

theorem sizes (s : Scale E R d) : 10 ≤ E ∧ E ≤ d ∧ 500000000*d ≤ R := by
  have h := s.minimum
  have r := s.large
  have p := s.positive
  have er : E ≤ R := by omega
  have rpos : 0 ≤ R := by omega
  have epos : 0 ≤ E := by omega
  have ed : E ≤ d := by
    apply (sq_le_sq₀ epos p.le).mp
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left er epos).trans s.upper
  refine ⟨h,ed,?_⟩
  apply (sq_le_sq₀ (by omega : (0:ℤ) ≤ 500000000*d) rpos).mp
  have a : d^2 ≤ (2*(d-1))^2 := (sq_le_sq₀ p.le (by omega)).mpr (by omega)
  linarith only [a,s.lower,mul_le_mul_of_nonneg_right r rpos]

theorem estimates (s : Scale E R d) :
    capacity (6*R+E) ≤ 12*(3*R^2+3*E*R) ∧
    capacity (6*R-4*E) < 12*(3*R^2-E*R) := by
  obtain ⟨h,e,r⟩ := s.sizes
  have big : 10*R ≤ E*R := mul_le_mul_of_nonneg_right h (by omega)
  have sm : E*E ≤ E*R := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have u : E ≤ R := by omega
  unfold capacity
  constructor <;> linarith only [big,sm,u,h]

end Scale
end TriAPX
