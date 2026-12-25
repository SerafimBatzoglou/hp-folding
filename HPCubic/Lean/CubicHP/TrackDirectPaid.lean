module

public import CubicHP.TrackDirectClock

/-! From checked tags and physical clock facts to one evaluator. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Opt Slide
noncomputable section

theorem Tile.direct_paid {d : Job} (s : d.Tile) (h : d.Core) (k : d.op.code ∈ directs) :
    d.localBoard.Draw d.free d.directPlan := by
  have v := h.direct_facts k
  have a := s.compact
  have f : 2 < d.op.width ∧ d.op.survivors = [0,2] ∧
      ∃ p q r, d.DirectBack p q r := by
    rcases v.tail with ⟨w,g,x⟩|⟨w,g,y,o,z,l⟩
    · exact ⟨by omega,by rw [Action.survivors,w,g]; rfl,_,_,_,s.direct_three h w x⟩
    exact ⟨by omega,by rw [Action.survivors,w,g]; rfl,_,_,_,s.direct_four h w y o z l⟩
  obtain ⟨b,m,p,q,r,t⟩ := f
  have y : d.width = 2 := by rw [a.full,group,Action.slots,v.plain,m]; rfl
  have pin := a.pin_time h (show 1 < d.width by omega)
    (show d.op.survivors[1]? = some 2 by rw [m]; rfl)
  have i : 1 ≤ d.op.width := by omega
  have l : 2 ≤ d.elapsed 1 := by
    have z : d.elapsed 0+2 ≤ d.elapsed 1 := h.elapsed_gap (by omega : 0 < d.op.width)
    omega
  have shape : Board.Direct (d.elapsed 1) (d.elapsed 2) d.directTime d.localBoard.duration :=
    ⟨l,h.elapsed_even i,(a.one_H h (by omega) v.reset).1,t.long,
      by rw [a.duration h]; exact h.elapsed_even le_rfl,
      fun e => ⟨t.start,t.bend e⟩⟩
  apply shape.draw h.known.live.ok _ y pin rfl
  refine shape.wins (directLeft d.op.code) p q r ?_ (a.original_H h i)
    (a.original_H h b.le) t.endH t.start ?_ t.middle t.late t.more (le_trans a.charge t.price)
  · simpa only [elapsed_zero] using a.original_H h (Nat.zero_le _)
  intro g
  have z : d.elapsed 0+4 ≤ d.elapsed 1 := h.long_time (by omega) (v.first g).2
  exact ⟨by omega,by simpa only [elapsed_zero] using a.next_H h (by omega) (v.first g).1⟩

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
