module

public import CubicHP.TrackDemand

/-! Every surviving final direct credit can be realized by the
ordinary ladder on that gap, in either reading direction. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Slide Weave
noncomputable section

variable {d : Job} {r i : ℕ}

namespace Known
variable (h : d.Known r)
include h

theorem marker_time (l : i ≤ d.width) :
    d.tickAt d.a + d.localBoard.time i = d.tickAt (d.a+i) := by
  rw [h.time i l]
  by_cases v : i = 0
  · simp [v]
  have e := h.live.increasing (Nat.pos_of_ne_zero v) l
  rw [Nat.add_zero] at e
  exact Nat.add_sub_of_le e.le

theorem marker_H (l : i ≤ d.width) (m : (d.mark (d.a+i)).dummy = false) :
    d.localBoard.H (d.localBoard.time i) := by
  rw [h.hydro _ (h.live.ok.le l le_rfl),h.marker_time l]
  have g := h.live.ordinary (show d.a+i < d.n by
    have := h.live.add_width
    have := h.live.endpoints
    omega)
  change d.w[date d.w d.o d.rev (d.mark (d.a+i))]? = some Letter.H
  rw [g.real m]
  exact (original (source_lt g.1 _) _).2.2

omit h in
theorem gap_charge (d : Job) (i : ℕ) :
    (d.localBoard.part i (i+1)).charge = d.billAt i := by
  rw [Board.part_charge _ (by omega)]
  change d.whole.due (d.a+(i+1)) - d.whole.due d.a -
    (d.whole.due (d.a+i) - d.whole.due d.a) = _
  rw [bill_sum,bill_sum,Finset.sum_range_succ]
  omega

theorem final_clock (g : d.FinalGap r i) :
    let s := d.localBoard.part i (i+1)
    2 < s.duration ∧ s.H 0 ∧ s.H (s.duration-1) := by
  let q := d.base+(d.op.width-1)
  have y := h.limit
  have p : 0 < d.op.width := h.batch.pos
  have u : q < minority d.w-1 := by unfold q; omega
  have n := h.outgoing g.direct
  have v : start d.w d.o d.rev q + 2 < start d.w d.o d.rev (q+1) := outgoing_long u n
  have l : i ≤ d.width := by have := g.last; omega
  have k : d.tickAt d.a + d.localBoard.time i = start d.w d.o d.rev q := by
    rw [h.marker_time l]
    simp [tickAt,tick,g.real,g.rank,Slot.cost,q]
  have t := h.fragment.finish g.full
  have b : d.tickAt d.a + d.localBoard.duration = start d.w d.o d.rev (q+1) := by
    rw [h.live.duration,show q+1 = d.base+d.op.width by unfold q; omega]
    simp [tickAt,tick,t.1,t.2.1,Slot.cost]
  have dur : (d.localBoard.part i (i+1)).duration =
      d.localBoard.duration - d.localBoard.time i := by
    rw [Board.part_length _ (by omega),g.last]
    rfl
  dsimp only
  rw [dur]
  refine ⟨by omega, h.marker_H l g.real, ?_⟩
  change d.localBoard.H (d.localBoard.time i +
    (d.localBoard.duration-d.localBoard.time i-1))
  rw [h.hydro _ (by omega),show d.tickAt d.a + (d.localBoard.time i +
      (d.localBoard.duration-d.localBoard.time i-1)) = start d.w d.o d.rev (q+1)-1 by omega]
  exact outgoing_H u n

theorem clipped_paid (v : ¬d.Main) : d.localBoard.Draw d.free d.localBoard.plain := by
  apply h.live.ok.assemble
  intro i j b
  have e := b.single
  subst j
  have u := h.live.ok.part b.lt.le b.bound
  have t : (d.localBoard.part i (i+1)).width = 1 := by simp [Board.part]
  rw [Board.plainPlan,← Board.part_length _ b.lt.le]
  by_cases p : 0 < d.billAt i
  · have l : i < d.width := b.bound
    have g := h.clipped v l p
    obtain ⟨a,m,n⟩ := h.final_clock g
    exact u.direct t _ ((gap_charge d i).trans g.unit) a m n
  apply u.one t
  rw [gap_charge d,show d.billAt i = 0 by omega]
  exact Wins.zero _ _ _

end Known
end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
