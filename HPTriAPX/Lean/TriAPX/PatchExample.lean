module
public import TriAPX.PatchRecover

/-! A guard-only three-frame instance. Choose a straight insert and
use no wall anchors or local disks. The recovery guarantee holds
on its explicit word for every allowed even radius. -/
@[expose] public section
namespace TriAPX.Patch
open Slots
variable {k : ℕ} (S : GuardScale k)

def window (even : S.R%2 = 0) : S.Window := by
  have := S.scales
  have := S.reserve
  have := S.ample
  have h := mul_le_mul_of_nonneg_right S.scales.1 (show 0 ≤ S.R by omega)
  exact {
    m := S.R/2
    l := S.R/2-3*S.K
    b := S.R/2+3*S.K
    H := 2
    mid := by omega
    west := by omega
    east := by omega
    before := by omega
    after := by omega
    even := by decide
    high := le_rfl
    low := by omega
    space := by omega }

namespace Timing
variable {S}

def plain (W : S.Window) : Timing S where
  W := W
  insert := (W.b-(W.m+c 0 k)).toNat
  east := 0
  west := 0
  right := le_rfl
  left := le_rfl
  reserve := by have := S.reserve; omega

theorem straight_length (W : S.Window) :
    ((plain W).insert : ℤ) =
    (W.plain (socket 1 S).1 (socket 1 S).2 (socket 0 S).1 (socket 0 S).2).path.len := by
  change ((W.b-(W.m+c 0 k)).toNat : ℤ) = W.b-(W.m+c 0 k)
  exact Int.toNat_of_nonneg (by have := socket 0 S; have := W.after; omega)

def bare (T : Timing S) : DiskLabels.Layout Two.noneHere Empty where
  outer := { Two.blank S.core with
    s := T.clock.s
    stop := fun z => z.1.elim }
  paired a := a.elim
  low a := a.1.elim
  start x := Fin.elim0 x.2
  rev x := Fin.elim0 x.2
  fits x := Fin.elim0 x.2
  clear a := a.1.elim
  disjoint x := Fin.elim0 x.2
  ordered h := Fin.elim0 h

theorem empty_fits (T : Timing S) : T.Fits T.bare where
  clock := rfl
  high a := a.1.elim
  anchors a := a.1.elim
  disks x := Fin.elim0 x.2

end Timing

variable (even : S.R%2 = 0)

def sample := Timing.plain (window S even)
abbrev instanceText := (sample S even).empty_fits.host

theorem recover {f : Fold (instanceText S even).word}
    (small : 44*(ceiling (instanceText S even).word-f.score) < k) :
    ∃ d, (sample S even).empty_fits.recover f = some d ∧
      (sample S even).empty_fits.roof.Recovered d S.E S.R :=
  (sample S even).empty_fits.registered small

end TriAPX.Patch
