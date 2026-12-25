module

public import HP3D.StripFlexUsual

/-! A binary cut mask for arbitrary consecutive blocks. Any marked adjacency merges two neighboring flags. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

def glue (x : Bool) : Flags → Flags
  | [] => [x]
  | _::t => true::t

def squeeze : ℕ → Flags → Flags
  | _, [] => []
  | m, x::f =>
    let c := squeeze (m/2) f
    if m%2=1 then glue x c else x::c

namespace Stretch

variable {u f : Flags}

theorem single (e : Stretch u f) (x : Bool) : Stretch (x::u) (x::f) := by
  cases x
  · exact .zero e
  exact .pos (w:=[true]) (by simp) (by simp) e

theorem glued (e : Stretch u f) (x : Bool) : Stretch (glue x u) (x::f) := by
  cases e with
  | nil => exact single .nil x
  | zero a => exact .pos (w:=[x,false]) (by simp) (by simp) a
  | @pos u f w l p a =>
    exact .pos (w:=x::w) (by simp) (by simp [l]) a

theorem ofCuts (m : ℕ) (f : Flags) : Stretch (squeeze m f) f := by
  induction f generalizing m with
  | nil => exact .nil
  | cons x f ih =>
    simp only [squeeze]
    split
    · exact (ih (m/2)).glued x
    exact (ih (m/2)).single x

end Stretch

open Burst.Lane

def archWord (h : Tape) (n m : ℕ) := squeeze m (Lane.word n h.v)
def netArch (h : Tape) (n m : ℕ) : ℤ :=
  ((archWord h n m).count true:ℤ) - (Lane.word n h.v).count true

def matchArch (r : Sheet) (h : Tape) (n m : ℕ) : Bool :=
  let c := archWord h n m
  decide (n≤27 ∧ n≤h.n ∧ c.length=r.n ∧ code c%2^r.shift=0) &&
    r.bits.testBit (code c/2^r.shift)

theorem takesArch {h : Tape} {r : Sheet} {n m : ℕ} {s : Burst.Shape}
    (g : s.checked) (e : s.base≤384)
    (l : r.n=s.n) (a : r.shift=s.shift) (b : r.bits=s.bits)
    (c : matchArch r h n m) (x : Bool) : Takes h x s s n (netArch h n m) := by
  simp only [matchArch,Bool.and_eq_true,decide_eq_true_eq,l,a,b] at c
  have z : s.fits (archWord h n m) := by
    simp only [Burst.Shape.fits,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨c.1.2.2,c.2⟩
  exact ⟨_,past c.1.2.1,size_word ..,stretched g e z (by rw [size_word];exact c.1.1)
    (Stretch.ofCuts ..) x⟩

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
