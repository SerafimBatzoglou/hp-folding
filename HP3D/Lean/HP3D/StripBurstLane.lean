module

public import HP3D.StripBurstHistory
public import HP3D.CompactVector

/-! Exact arithmetic on independently biased columns, for the packed strip replay. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

def Safe (k n x : ℕ) :=
  x < Wide.base k ^ n ∧ ∀ i<n, digit k x i < bias k

theorem small (k : ℕ) : 0 < bias k ∧ bias k < Wide.base k ∧ Wide.base k = 2*bias k := by
  unfold bias Wide.base
  rw [pow_succ]
  have := Nat.two_pow_pos k
  omega

variable {k n i x y : ℕ} {f g : ℕ → ℕ}

theorem pack_eq_of (h : ∀ i<n, f i=g i) : Wide.pack k f n=Wide.pack k g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Wide.pack,Wide.pack,h n (by omega),ih (fun j hj => h j (by omega))]

theorem ext (a : x < Wide.base k ^ n) (b : y < Wide.base k ^ n)
    (h : ∀ i<n, digit k x i=digit k y i) : x=y := by
  have l := pack_eq_of (k:=k) h
  rwa [Compact.Vector.unpack,Compact.Vector.unpack,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at l

theorem pack_add (k n : ℕ) (f g : ℕ → ℕ) :
    Wide.pack k (fun i => f i + g i) n = Wide.pack k f n + Wide.pack k g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack_succ,pack_succ,pack_succ,ih,Nat.mul_add];omega

theorem pack_scale (k n c : ℕ) (f : ℕ → ℕ) :
    Wide.pack k (fun i => c*f i) n = c*Wide.pack k f n := by
  induction n with
  | zero => simp [Wide.pack]
  | succ n ih => rw [pack_succ,pack_succ,ih];ring

theorem unpack (a : x < Wide.base k^n) : Wide.pack k (digit k x) n = x := by
  rw [Compact.Vector.unpack,Nat.mod_eq_of_lt a]

theorem digit_and (k i x y : ℕ) :
    digit k (x &&& y) i = digit k x i &&& digit k y i := by
  simp only [digit,Wide.base,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem digit_xor (k i x y : ℕ) :
    digit k (x ^^^ y) i = digit k x i ^^^ digit k y i := by
  simp only [digit,Wide.base,Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
