module

public import HP3D.SixSignal

/-! The column window read by a fixed external test across all shifts of a target row. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Columns
noncomputable section

structure Panel (t : Sample) where
  line : Line
  x : ℤ
  rev : Bool
  start : ℕ
  len : ℕ
  fits : start+len ≤ t.len
  found : line.Match (t.partWord start len) rev

namespace Panel

variable {t : Sample} {s : ℕ} (r : Panel t)

theorem width : Columns.span (t.partWord r.start r.len) = r.line.len := by
  rw [Columns.span,← pairMask.size,← Line.active_masks,r.found,Line.scan_size]

def margin (s : ℕ) (u : ℤ) := r.x+s ≤ u+1 ∧ u+2 ≤ r.x+r.line.len

def left (b : Fin s) := r.x + b.val
def free (u : ℤ) (b : Fin s) := Line.vacant (r.left b) u r.line

def order (s : ℕ) : Fin s ≃ Fin s := if r.rev then Equiv.refl _ else Fin.revPerm

def startAt (s : ℕ) (u : ℤ) :=
  if r.rev then (r.x+r.line.len-2-u).toNat else (u+1-r.x-s).toNat

variable {u : ℤ}

def window (e : r.margin s u) : Window t s where
  b := r.start
  n := r.len
  x := r.startAt s u
  fits := r.fits
  space := by
    rw [r.width]
    unfold margin at e
    unfold startAt
    split <;> omega
  order := r.order s

theorem location (e : r.margin s u) (b : Fin s) :
    r.line.pairAt (r.left b) r.rev ((r.window e).x+((r.window e).order b).val) = u := by
  unfold margin at e
  cases h : r.rev
  · simp only [window,Line.pairAt,left,order,startAt,h,Bool.false_eq_true,ite_false]
    change r.x+↑b.val+↑((u+1-r.x-s).toNat+b.rev.val) = u
    rw [Fin.val_rev]; omega
  simp [window,Line.pairAt,left,order,startAt,h]
  omega

theorem success (e : r.margin s u) {b : Fin s} (h : (r.window e).sees pairMask b = true) :
    r.free u b ∧ r.free (u+1) b := by
  have g := r.found.pair (i:=(r.window e).x+((r.window e).order b).val)
    (of_decide_eq_true h) (r.left b)
  rwa [r.location e] at g

theorem success3 (e : r.margin s u) (side : Bool) {b : Fin s}
    (h : (r.window e).sees (tripleMask (xor side r.rev)) b = true) :
    r.free (u+(if side then -1 else 2)) b := by
  have g := r.found.triple (i:=(r.window e).x+((r.window e).order b).val) side
    (of_decide_eq_true h) (r.left b)
  rwa [r.location e] at g

end Panel
end

end Tiles

end HP3D.Profile.Runs
