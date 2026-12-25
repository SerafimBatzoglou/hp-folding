module

public import CubicHP.TrackJoinPattern

/-! Deleting the first internal marker increases the distance from
the paid corner to the new endpoint by at least two. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Slide Opt
noncomputable section

variable {d : Job}

theorem Core.join_paid (h : d.Core) (c : d.op.code = 2) :
    d.localBoard.Draw d.free (d.localBoard.joinWalk (d.cornerTime 0)) := by
  obtain ⟨p,b,f,g,r,z⟩ := h.join_facts c
  have u := p.width
  have m := h.known.limit
  have a := p.time h (show 0 < d.width by omega)
  have y := p.time h (show 1 < d.width by omega)
  change d.tickAt d.a + d.localBoard.time 0 = start d.w d.o d.rev d.base at a
  change d.tickAt d.a + d.localBoard.time 1 = start d.w d.o d.rev (d.base+2) at y
  rw [h.known.live.ok.first,Nat.add_zero] at a
  have e : InteriorHit (entry d.stock d.base) := by rw [f]; decide
  obtain ⟨k,l,n,j⟩ := inner_delay (i := d.o) (j := d.rev)
    (show d.base < minority d.w-1 by omega) e
  have v := spacing (show d.base+1 < minority d.w-1 by omega) d.o d.rev
  change 3 ≤ d.cornerTime 0 at k
  change start d.w d.o d.rev d.base + d.cornerTime 0 + 3 ≤
    start d.w d.o d.rev (d.base+1) at l
  change start d.w d.o d.rev (d.base+1)+2 ≤ start d.w d.o d.rev (d.base+2) at v
  have t : d.cornerTime 0+5 ≤ d.localBoard.time 1 := by omega
  apply Board.Joined.paid _ h.known.live.ok
  refine ⟨b,⟨k,t,n,h.known.live.ok.even 1 (by exact le_trans (by decide : 1 ≤ 2) b)⟩,?_,?_,
    h.known.marker_H (show 1 ≤ d.width by omega) (p.pins h (by omega)).2,
    le_trans h.known.gross g.le,z,r⟩
  · rw [← h.known.live.ok.first]
    exact h.known.marker_H (Nat.zero_le _) (p.pins h (by omega)).2
  have w : 1 ≤ d.width := by omega
  rw [h.known.hydro _ (le_trans (by omega : d.cornerTime 0 ≤ d.localBoard.time 1)
      (h.known.live.ok.le w le_rfl)),a]
  exact j

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
