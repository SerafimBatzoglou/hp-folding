module
public import TriAPX.SizedCatalog

/-! Supply anchors precede the turn anchors on the right. Even
turns are on the right, odd turns on the left. Each final turn
receives g consecutive anchors. -/
@[expose] public section
namespace TriAPX.Patch
open Finset

theorem maxLabel {D : DiskLabels} (palette : Code.palette ≤ D.wall)
    (n : Bool → ℕ) (f : Bool) (i : ℕ) : markLabel n f i ≤ D.bound := by
  apply (Code.label_range (alphabet f) (n f) i).2.trans
  unfold alphabet DiskLabels.bound DiskLabels.base
  split <;> omega

theorem chargeBound {D : DiskLabels} (palette : Code.palette ≤ D.wall)
    (n : Bool → ℕ) (f : Bool) :
    chargeH n f ≤ (n f : ℤ)*(4*(D.bound : ℤ)+6) := by
  unfold chargeH
  calc
    _ ≤ ∑ _ ∈ range (n f), (4*(D.bound : ℤ)+6) :=
      sum_le_sum (by intro i _; have := maxLabel palette n f i; omega)
    _ = _ := by simp

namespace Dimensions
variable (P : Dimensions)

def initial (f : Bool) := if f then P.N else 0
def singles (f : Bool) := if f then P.q/2+1 else P.q/2
def stem (f : Bool) := P.initial f + P.singles f
def count (f : Bool) := P.stem f + P.g
def stripWidth (f : Bool) (i : ℕ) := 2*(markLabel P.count f i : ℤ)+4

theorem anchorsTotal : P.count true+P.count false = P.N+P.q+2*(100*P.n) := by
  have := P.counts
  simp only [count,stem,initial,singles,g,ite_true,Bool.false_eq_true,ite_false] at *
  omega

theorem capacity : chargeH P.count true + chargeH P.count false ≤ P.B := by
  have total : (P.count true : ℤ)+P.count false ≤ 8000*(P.n : ℤ) := by
    have := P.anchorsTotal
    have := P.columns
    have := P.counts
    have := P.live
    omega
  have u := add_le_add (chargeBound P.palette P.count true) (chargeBound P.palette P.count false)
  rw [←add_mul] at u
  apply u.trans
  apply (mul_le_mul_of_nonneg_right total (by omega)).trans
  unfold B upperRate
  push_cast
  exact le_of_eq (by ring)

theorem widthBound (f : Bool) (i : ℕ) : 4 ≤ P.stripWidth f i ∧ P.stripWidth f i ≤ P.E := by
  have a := maxLabel P.palette P.count f i
  have b : upperRate P.D.bound ≤ upperRate P.D.bound*P.n :=
    le_mul_of_one_le_right (Nat.zero_le _) P.live
  have c : ((upperRate P.D.bound : ℕ) : ℤ) ≤ P.B := Int.ofNat_le.mpr b
  have := P.frame
  unfold upperRate at c
  unfold stripWidth
  omega

theorem room : 10 ≤ P.K ∧ P.K ≤ P.E ∧ 10^6*P.E ≤ P.M ∧ 10000*P.port ≤ P.M := by
  have := P.frame
  have := P.buffer
  have := P.terminal
  have := P.spacing
  omega

end Dimensions
end TriAPX.Patch
