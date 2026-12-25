module

public import HP3D.StripBurstMax

/-! Constant vectors, exact safety test, and fieldwise addition below the full radix. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

def limit (k n : ℕ) := (1 : ℕ) <<< ((k+1)*n)
def units (k n : ℕ) := (limit k n - 1) / (Wide.base k - 1)
def fill (k n r : ℕ) := r * units k n

theorem limit_eq (k n : ℕ) : limit k n = Wide.base k ^ n := by
  rw [limit,Nat.shiftLeft_eq,one_mul,pow_mul,Wide.base]

theorem geometric (k n : ℕ) :
    Wide.base k ^ n = 1 + (Wide.base k - 1) * Wide.pack k (fun _ => 1) n := by
  induction n with
  | zero => simp [Wide.pack]
  | succ n ih =>
    have e : Wide.base k = Wide.base k - 1 + 1 := by have := Wide.pos k;omega
    rw [pow_succ,pack_succ,mul_one,Nat.mul_add,← add_assoc,← ih]
    conv => lhs; rhs; rw [e]
    ring

theorem fill_eq (k n r : ℕ) : fill k n r = Wide.pack k (fun _ => r) n := by
  have b : 0 < Wide.base k - 1 := by have := small k;omega
  rw [fill,units,limit_eq,geometric,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ b,
    ← pack_scale]
  simp only [mul_one]

def markedBits (k n : ℕ) := fill k n (bias k)
def clean (k n x : ℕ) : Bool := (x &&& markedBits k n) == 0
def check (k n x : ℕ) : Bool := decide (x < limit k n) && clean k n x

variable {k n i x y r : ℕ}

theorem marker_eq (k n : ℕ) : markedBits k n = Wide.marker k n := fill_eq ..

theorem cleaned (h : clean k n x) (l : i<n) : digit k x i < bias k := by
  simp only [clean,marker_eq,beq_iff_eq] at h
  by_contra! e
  have u := congrArg (fun z => z.testBit (k+(k+1)*i)) h
  simp only [Nat.testBit_and,(Wide.flag ..).mpr e,Wide.marked l,Bool.and_true,
    Nat.zero_testBit,Bool.true_eq_false] at u

theorem checked (h : check k n x) : Safe k n x := by
  simp only [check,limit_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,fun _ l => cleaned h.2 l⟩

theorem filling (l : i<n) (b : r < Wide.base k) : digit k (fill k n r) i = r := by
  rw [fill_eq]
  exact (Wide.fits (k:=k) (n:=n) (f:=fun _ => r) (fun _ _ => b)).2 i l

theorem filled (n : ℕ) (b : r < bias k) : Safe k n (fill k n r) := by
  have m := b.trans (small k).2.1
  refine ⟨?_,fun i l => by rwa [filling l m]⟩
  rw [fill_eq]
  exact (Wide.fits (f:=fun _ => r) (fun _ _ => m)).1

theorem adding (a : Safe k n x) (b : Safe k n y) :
    x+y < Wide.base k^n ∧ ∀ i<n, digit k (x+y) i = digit k x i + digit k y i := by
  have h (j : ℕ) (l : j<n) : digit k x j + digit k y j < Wide.base k := by
    have := a.2 j l
    have := b.2 j l
    have := small k
    omega
  have p := Wide.fits (f:=fun j => digit k x j+digit k y j) h
  rwa [pack_add,unpack a.1,unpack b.1] at p

theorem added (a : Safe k n x) (b : Safe k n y) (c : clean k n (x+y)) :
    Safe k n (x+y) := ⟨(adding a b).1,fun _ l => cleaned c l⟩

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
