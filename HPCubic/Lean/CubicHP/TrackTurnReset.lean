module

public import CubicHP.TrackArcTime

/-! A deletion at one followed by a real or synthetic short
gap. Both branches place the second edited pin at the same time. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Opt Slide
noncomputable section

def letterAt (d : Job) (i : ℕ) := entry d.stock (d.base+i)

structure TurnReset (d : Job) : Prop where
  size : d.op.width = 3
  skip : d.op.rule.deleted = [1]
  single : d.op.rule.direct = false
  short : d.op.rule.padLong = true ∨ d.letterAt 2 = 1

variable {d : Job}

theorem Tile.reset_two (s : d.Tile) (h : d.Core) (p : d.TurnReset) :
    d.localBoard.ResetTwo (d.elapsed 2) := by
  obtain ⟨w,u,f,g⟩ := p
  have a := s.compact
  have l := a.lower
  have m : d.op.survivors = [0,2] := by rw [Action.survivors,w,u]; rfl
  have b := a.pin_time h (show 1 < d.width by omega)
    (show d.op.survivors[1]? = some 2 by rw [m]; rfl)
  refine ⟨l,b,?_,h.known.quiet_tail l f (by rw [s.anchor]; decide)⟩
  have z : d.op.long = !(short (d.letterAt 2)) := by rw [long_eq,w]; rfl
  by_cases e : short (d.letterAt 2)
  · have v : d.width = 2 := by rw [a.full,group,Action.slots,m,z,e]; simp
    have t := a.duration h
    rw [Board.duration,show d.localBoard.width = 2 from v,w] at t
    exact t.trans (h.elapsed_short (by omega : 2 < d.op.width) e)
  have y : (d.op.rule.padLong && d.op.long) = true := by
    rw [g.resolve_right (fun eq => e (by rw [eq]; rfl)),z,Bool.eq_false_iff.mpr e]; rfl
  have x : d.group.length = 3 := by rw [group,Action.slots,m,ite_eq_left y]; rfl
  have t := h.known.fragment.inside 2 l (by rw [x]; decide)
  rw [Nat.zero_add,group,Action.slots,m,ite_eq_left y,w] at t
  have eq : d.mark (d.a+2) = ⟨d.base+2,d.owner,true,0⟩ := (Option.some.inj t).symm
  have r := h.known.marker_time l
  rw [show d.tickAt (d.a+2) = start d.w d.o d.rev (d.base+2)+2 by rw [tickAt,eq]; rfl] at r
  have := h.elapsed_tick (show 2 ≤ d.op.width by omega)
  omega

theorem Tile.turn_marks (s : d.Tile) (h : d.Core) (w : d.op.width = 3) :
    2 ≤ d.elapsed 1 ∧ d.elapsed 1 % 2 = 0 ∧ d.elapsed 2 % 2 = 0 ∧
    d.localBoard.H 0 ∧ d.localBoard.H (d.elapsed 1) ∧ d.localBoard.H (d.elapsed 2) := by
  have a := s.compact
  have p := h.elapsed_lt (by decide : 0 < 1) (by omega)
  have e := h.elapsed_even (by omega : 1 ≤ d.op.width)
  exact ⟨by omega,e,h.elapsed_even (by omega),by simpa [elapsed] using a.original_H h (Nat.zero_le _),
    a.original_H h (by omega),a.original_H h (by omega)⟩

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
