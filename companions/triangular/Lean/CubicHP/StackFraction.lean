module

public import CubicHP.StackSearch

/-! Compute greatest common divisors and identify the canonical integer numerator and denominator. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x : U → Tape} {n m : U → ℕ}

theorem Count.gcd (a : Count k x n) (b : Count k x m) (h : ∀ u, 0 < m u) :
    Count k x (fun u => (n u).gcd (m u)) := by
  have i := index k x m
  have c := const (tag k m) (seek x m) 0
  have l := ((a.onSeek m).modulo i (fun _ => Nat.succ_pos _)).eq c
  have r := ((b.onSeek m).modulo i (fun _ => Nat.succ_pos _)).eq c
  have t : Fast (tag k m) (seek x m)
      (fun v => [decide ((v.2.val+1) ∣ n v.1 ∧ (v.2.val+1) ∣ m v.1)]) := by
    apply (l.guard r (Fast.const _ _ [false])).congr
    intro u
    by_cases e : n u.1 % (u.2.val+1) = 0 <;> simp [Nat.dvd_iff_mod_eq_zero,e]
  apply (b.greatest (fun u i => i ∣ n u ∧ i ∣ m u) t).congr
  intro u
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨Nat.gcd_le_right _ (h u),fun _ => ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩,?_⟩
  rintro i hi _ ⟨e,f⟩
  exact Nat.not_le_of_gt hi
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (h u)) (Nat.dvd_gcd e f))

theorem canonical (a b : ℕ) (h : 0 < b) :
    ((a:ℚ)/b).num.toNat = a / a.gcd b ∧ ((a:ℚ)/b).den = b / a.gcd b := by
  have e : (a:ℚ)/b = Rat.divInt a b := by rw [Rat.divInt_eq_div]; simp
  have p : 0 < (b:ℤ) := by omega
  rw [e,Rat.num_divInt,Rat.den_divInt,Int.sign_eq_one_of_pos p,one_mul,ite_eq_right p.ne']
  simp [Int.gcd,Nat.gcd_comm]
  rw [← Int.natCast_ediv,Int.toNat_natCast]

theorem floor_div (a b : ℕ) : ⌊(a:ℚ)/b⌋₊ = a / b := by
  rw [← Int.floor_toNat,Rat.floor_natCast_div_natCast]
  rw [← Int.natCast_ediv,Int.toNat_natCast]

end CubicHP.Machine.Stack
