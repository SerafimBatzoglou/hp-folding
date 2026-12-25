module

public import HP3D.StripBurstLane

/-! Compare every pair of fields by a single biased subtraction. No borrow can cross a field boundary. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

def delta (k n x y : ℕ) := Wide.marker k n + x - y
def high (k n x y : ℕ) := delta k n x y &&& Wide.marker k n

variable {k n i x y : ℕ}

theorem difference (a : Safe k n x) (b : Safe k n y) :
    delta k n x y = Wide.pack k (fun j => bias k + digit k x j - digit k y j) n := by
  have h : Wide.marker k n+x =
      Wide.pack k (fun j => bias k+digit k x j-digit k y j) n + y := by
    have u : Wide.marker k n+x=Wide.pack k (fun j => bias k+digit k x j) n := by
      rw [pack_add,unpack a.1]; rfl
    rw [u]
    have e := pack_add k n (fun j => bias k+digit k x j-digit k y j) (digit k y)
    rw [unpack b.1] at e
    rw [← e]
    apply pack_eq_of
    intro j g
    have := b.2 j g
    omega
  rw [delta,h,Nat.add_sub_cancel]

theorem happens (a : Safe k n x) (b : Safe k n y) (h : i<n) :
    (delta k n x y).testBit (k+(k+1)*i) = true ↔ digit k y i ≤ digit k x i := by
  have l (j : ℕ) (hj : j<n) : bias k + digit k x j - digit k y j < Wide.base k := by
    have := a.2 j hj
    have := small k
    omega
  rw [Wide.flag,difference a b,(Wide.fits (f:=fun j => bias k+digit k x j-digit k y j) l).2 i h]
  have := b.2 i h
  omega

def winner (k x y i : ℕ) := if digit k y i ≤ digit k x i then 1 else 0

theorem win_small (k x y i : ℕ) : winner k x y i ≤ 1 := by unfold winner;split <;> omega

theorem isolate (k x i : ℕ) :
    digit k x i &&& bias k = if x.testBit (k+(k+1)*i) then bias k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases g : j=k
  · subst j
    simp only [bias,Nat.testBit_two_pow,decide_true,Bool.and_true,digit,Wide.base,
      Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true (Nat.lt_succ_self k),
      Bool.true_and,add_comm ((k+1)*i)]
    split <;> simp_all
  split <;> simp [bias,Ne.symm g]

theorem highs (a : Safe k n x) (b : Safe k n y) :
    high k n x y = bias k * Wide.pack k (winner k x y) n := by
  have z (j : ℕ) (_ : j<n) : bias k < Wide.base k := (small k).2.1
  obtain ⟨h,l⟩ := Wide.fits (f:=fun _ => bias k) z
  have m (j : ℕ) (_ : j<n) : bias k * winner k x y j < Wide.base k := by
    unfold winner
    split <;> simp [(small k).2.1,Wide.pos]
  obtain ⟨p,q⟩ := Wide.fits (f:=fun j => bias k*winner k x y j) m
  rw [← pack_scale]
  apply ext (x:=high k n x y) (Nat.and_le_right.trans_lt h) p
  intro j g
  rw [high,digit_and,Wide.marker,l j g,q j g,isolate,winner]
  simp only [happens a b g]
  split <;> simp

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
