module

public import HP3D.SixLedger

/-! Combine row geometry and the two prices at the actual service thresholds. The return error is budgeted against the panel length. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns FaceRows Parse
noncomputable section
namespace Accounts

variable {t : Sample}

def input (r : Panel t) := t.partWord r.start r.len

structure Prepared (r : Panel t) : Prop where
  done : Done r.line
  exactRow : ∃ p q, Part (orient r.rev (input r)) p r.line q
  dense : Parse.Dense t.span (orient r.rev (input r))

def balance (u v r w s : ℕ) (W y z i : ℤ) (δ : ℝ) (p : Panel t) :=
  let l := p.line
  income (Bid.six u v r w).money (input p) + FaceRows.bonds l.word + removal l.chunks -
    (33/2*l.len + refund l.chunks + restored l + 4 +
      ((r:ℝ)+w)/1000000 * loss t.span s W y z i l p.len + 56*δ*p.len)

def fee (r w : ℕ) (δ : ℝ) (g : ℤ → Bool) (p : Panel t) :=
  let k := along p.x (served g countRun) p.line
  let h := along p.x (served g countHH) p.line
  ((r:ℝ)*k+w*h)/1000000 - 56*δ*k

theorem invoice {p : Panel t} (a : Prepared p) (e : p.x=0)
    (u v r w s : ℕ) (W y z i : ℤ) {δ : ℝ} (d : 0 ≤ δ) :
    balance u v r w s W y z i δ p ≤
      reserve u v p.line.chunks + fee r w δ (band s W y z i) p := by
  obtain ⟨b,c,h⟩ := a.exactRow
  obtain ⟨j,k,n⟩ := both h a.dense s W y z i
  have size : (input p).length=p.len := t.size_part p.fits
  rw [size] at j k n
  have j' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr j) (Nat.cast_nonneg r)
  have k' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr k) (Nat.cast_nonneg w)
  have n' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr n) d
  push_cast at j' k'
  unfold balance fee
  dsimp only
  rw [bill u v r w h,e]
  linarith only [base a.done u v,j',k',n']

end Accounts
end

end Tiles

end HP3D.Profile.Runs
