module

public import CubicHP.TrackReturnScore

/-! Common facts for two-gap tiles obtained by deleting marker one.
A long outgoing crossing supplies an H just before its endpoint. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Slide Opt
noncomputable section

variable {d : Job} {i : ℕ}

theorem Compact.prior_H (s : d.Compact) (h : d.Core) (l : i < d.op.width)
    (v : Outgoing (d.letterAt i)) :
    d.elapsed i+4 ≤ d.elapsed (i+1) ∧ d.localBoard.H (d.elapsed (i+1)-1) := by
  have m := h.known.limit
  have b : d.base+i < minority d.w-1 := by omega
  have r := outgoing_H (i := d.o) (j := d.rev) b v
  have e := outgoing_long (i := d.o) (j := d.rev) b v
  rw [Nat.add_assoc] at r e
  have x := h.elapsed_tick l.le
  have y := h.elapsed_tick (show i+1 ≤ d.op.width by omega)
  have := h.elapsed_even l.le
  have := h.elapsed_even (show i+1 ≤ d.op.width by omega)
  have := s.elapsed_bound h (show i+1 ≤ d.op.width by omega)
  refine ⟨by omega,?_⟩
  rw [h.known.hydro _ (by omega),show d.tickAt d.a + (d.elapsed (i+1)-1) =
    start d.w d.o d.rev (d.base+(i+1))-1 by omega]
  exact r

theorem Core.elapsed_gap (h : d.Core) (l : i < d.op.width) :
    d.elapsed i+2 ≤ d.elapsed (i+1) := by
  have := h.elapsed_lt (show i < i+1 by omega) (by omega)
  have := h.elapsed_even l.le
  have := h.elapsed_even (show i+1 ≤ d.op.width by omega)
  omega

structure SingleDrop (d : Job) : Prop where
  size : d.op.width = 3
  skip : d.op.rule.deleted = [1]
  plain : d.op.rule.padLong = false

theorem Tile.two_gap (s : d.Tile) (h : d.Core) (u : d.SingleDrop) :
    d.localBoard.width = 2 ∧ d.localBoard.time 1 = d.elapsed 2 ∧
    d.localBoard.duration = d.elapsed 3 := by
  obtain ⟨w,f,p⟩ := u
  have a := s.compact
  have m : d.op.survivors = [0,2] := by rw [Action.survivors,w,f]; rfl
  refine ⟨?_,a.pin_time h (by have := a.lower; omega) (by rw [m]; rfl),by rw [a.duration h,w]⟩
  change d.width = 2
  rw [a.full,group,Action.slots,p,m]
  rfl

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
