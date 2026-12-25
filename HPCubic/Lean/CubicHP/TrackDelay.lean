module

public import CubicHP.TrackDelayPattern

/-! Delay in both physical directions. A two-step entrance requires
the second crossing. Otherwise take the first crossing below. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Weave Cost CubicHP.Machine.Stack
noncomputable section

def Slide.Board.delay (s : Board) (a b : ℕ) : Line :=
  if s.time 1 = 2 then s.finish (leftTurn (s.time 2-s.time 1-b) (s.time 2)) true
  else s.subway a true

namespace Frontier.Interval.Edit.Job

def later (d : Job) := delayAt d.w d.o d.rev (d.base+1) 2

variable {d : Job}

theorem Core.short_delay (h : d.Core) (p : d.DelayFacts) (a : d.localBoard.time 1 = 2) :
    d.localBoard.LeftTurn (d.localBoard.time 2-d.localBoard.time 1-d.later) := by
  have room := p.room
  have x := h.time_eq p.clean (show 1 ≤ d.width by omega)
  have y := h.time_eq p.clean (show 2 ≤ d.width by omega)
  have l := h.known.limit
  have u := p.extent
  obtain ⟨b,c,e,r⟩ := second_probe (i := d.o) (j := d.rev)
    (show d.base+1 < minority d.w-1 by omega) p.mid
  let j := probe d.w d.o d.rev (d.base+1) 2
  change start d.w d.o d.rev (d.base+1) + 5 ≤ j at b
  change j+3 ≤ start d.w d.o d.rev (d.base+2) at c
  change j%2 ≠ start d.w d.o d.rev (d.base+2)%2 at e
  have g : d.later = j - start d.w d.o d.rev (d.base+1) := rfl
  have := h.known.live.ok.even 2 room.le
  refine ⟨a,⟨by omega,by omega,by omega,by omega⟩,
    h.known.marker_H (by omega : 1 ≤ d.width) (h.pins p.clean (by omega)).2,?_,
    h.known.marker_H room.le (h.pins p.clean room.le).2,le_trans h.known.gross p.cap.le⟩
  rw [h.known.hydro _ (le_trans (Nat.sub_le _ _) (h.known.live.ok.le room.le le_rfl)),
    show d.tickAt d.a + (d.localBoard.time 2 -
      (d.localBoard.time 2-d.localBoard.time 1-d.later)) = j by omega]
  exact r

theorem Core.delay_paid (h : d.Core) (c : d.op.code = 3) :
    d.localBoard.Draw d.free (d.localBoard.delay (d.cornerTime 1) d.later) := by
  have p := h.delay_facts c
  unfold Board.delay
  split <;> rename_i a
  · exact (h.short_delay p a).paid h.known.live.ok p.reset
  have room := p.room
  have u := p.extent
  have l := h.known.limit
  have m := h.time_eq p.clean (show 0 ≤ d.width by omega)
  rw [Nat.add_zero,h.known.live.ok.first,Nat.add_zero] at m
  have y := h.time_eq p.clean (show 1 ≤ d.width by omega)
  have f : ¬Opt.short (Opt.entry d.stock d.base) := by
    intro t
    have := (short_gap (show d.base < minority d.w-1 by omega) d.o d.rev).mp t
    omega
  have r : InteriorHit (Opt.entry d.stock (d.base+1)) := by
    have v := p.mid
    simp only [List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with v|v <;> rw [v] <;> decide
  have e := h.below room.le (by omega) (fun _ _ => h.time_eq p.clean (by omega))
    (fun _ _ => (h.pins p.clean (by omega)).2) f r p.cap.le
  exact e.paid h.known.live.ok p.reset

end Frontier.Interval.Edit.Job

end
end CubicHP.Ratio
