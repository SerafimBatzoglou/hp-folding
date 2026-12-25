module

public import HP3D.StripBurstFill

/-! Fast comparison, selection, and extraction of whole groups of fields. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

def top (k n x y : ℕ) :=
  let m := markedBits k n
  (m + x - y) &&& m

def covers (k n x y : ℕ) := top k n x y == markedBits k n
def merge (k n x y : ℕ) :=
  let z := top k n x y
  y ^^^ ((y ^^^ x) &&& (z - (z >>> k)))

def low (k n x : ℕ) := x % limit k n
def skip (k n x : ℕ) := x >>> ((k+1)*n)

variable {k n i x y : ℕ}

theorem cover (a : Safe k n x) (b : Safe k n y) (c : covers k n x y)
    (h : i<n) : digit k y i ≤ digit k x i := by
  apply covered a b _ h
  simpa only [covers,top,marker_eq,beq_iff_eq,high,delta] using c

theorem merge_eq (k n x y : ℕ) : merge k n x y = maximum k n x y := by
  simp only [merge,top,marker_eq,maximum,mask,high,delta]

theorem merged (a : Safe k n x) (b : Safe k n y) : Safe k n (merge k n x y) := by
  rw [merge_eq];exact maximum_safe a b

theorem bigger (a : Safe k n x) (b : Safe k n y) (h : i<n) :
    digit k (merge k n x y) i = max (digit k x i) (digit k y i) := by
  rw [merge_eq,maxima a b h]

theorem below (k x : ℕ) (h : i<n) : digit k (low k n x) i = digit k x i := by
  rw [low,limit_eq,← Compact.Vector.unpack]
  exact (Wide.fits (k:=k) (n:=n) (f:=digit k x)
    (fun _ _ => Nat.mod_lt _ (Wide.pos k))).2 i h

theorem lowered {m : ℕ} (a : Safe k n x) (h : m ≤ n) : Safe k m (low k m x) := by
  constructor
  · rw [low,limit_eq]
    exact Nat.mod_lt _ (Nat.pow_pos (Wide.pos k))
  intro j l
  rw [below k x l]
  exact a.2 j (l.trans_le h)

theorem skipped (k m x i : ℕ) : digit k (skip k m x) i = digit k x (m+i) := by
  rw [skip,digit,digit,← Nat.shiftRight_add,mul_add]

theorem faint (a : x < Wide.base k ^ n) (h : n ≤ i) : digit k x i = 0 := by
  rw [digit_div,Nat.div_eq_of_lt (a.trans_le (Nat.pow_le_pow_right (Wide.pos k) h)),
    Nat.zero_mod]

theorem shifted (a : Safe k n x) (m : ℕ) : Safe k n (skip k m x) := by
  refine ⟨(Nat.shiftRight_le _ _).trans_lt a.1,?_⟩
  intro j _
  rw [skipped]
  by_cases e : m+j<n
  · exact a.2 _ e
  rw [faint a.1 (by omega)]
  exact (small k).1

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
