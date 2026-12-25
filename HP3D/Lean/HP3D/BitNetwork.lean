module

public import HP3D.SlideCover

/-! A sequence of bit switches describes an arbitrary fixed gather, including repeated readings. The identity of the selected input position is independent of the data. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

namespace Batch

namespace Net

structure Switch where
  stride : ℕ
  fromHigh : ℕ
  fromLow : ℕ

def select (m x y : ℕ) := y ^^^ (m &&& (x ^^^ y))
theorem selection (m x y i : ℕ) :
    (select m x y).testBit i = if m.testBit i then x.testBit i else y.testBit i := by
  simp only [select,Nat.testBit_xor,Nat.testBit_and]
  cases m.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl

def Switch.signal (s : Switch) (x : ℕ) :=
  select s.fromHigh (x >>> s.stride)
    (select (s.fromLow <<< s.stride) (x <<< s.stride) x)

def Switch.source (s : Switch) (i : ℕ) :=
  if s.fromHigh.testBit i then s.stride+i
  else if (s.fromLow <<< s.stride).testBit i then i-s.stride else i

theorem Switch.spec (s : Switch) (x i : ℕ) :
    (s.signal x).testBit i = x.testBit (s.source i) := by
  rw [signal,source,selection,selection,Nat.testBit_shiftRight,Nat.testBit_shiftLeft x]
  split
  · rfl
  split
  next h =>
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at h
    rw [h.1,Bool.true_and]
  rfl

abbrev Network := List Switch

def gather (p : Network) (x : ℕ) := p.foldr Switch.signal x
def locate (p : Network) (i : ℕ) := p.foldl (fun k s => s.source k) i

theorem spec (p : Network) (x i : ℕ) : (gather p x).testBit i = x.testBit (locate p i) := by
  induction p generalizing i with
  | nil => rfl
  | cons s p ih =>
    change (s.signal (gather p x)).testBit i = x.testBit (locate p (s.source i))
    rw [Switch.spec,ih]

def applyTo (p : Network) (x : ℕ) := allBits &&& gather p x

theorem selected (p : Network) (x : ℕ) {i : ℕ} (h : i < size) :
    (applyTo p x).testBit i = x.testBit (locate p i) := by
  rw [applyTo,Nat.testBit_and,(active i).mpr h,Bool.true_and,spec]

end Net

end Batch
end Local
end
end HP3D.Profile
