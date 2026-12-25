module

public import CubicHP.TrackTileCases

/-! Original marker times survive as H times even when a marker
has been removed from the edited layout. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Opt Circle
noncomputable section

def elapsed (d : Job) (i : ℕ) :=
  start d.w d.o d.rev (d.base+i) - start d.w d.o d.rev d.base

variable {d : Job} {i j : ℕ}

theorem Core.zero_tick (h : d.Core) :
    d.tickAt d.a = start d.w d.o d.rev d.base := by
  have e := h.known.batch.valid.first_slot d.base d.owner
  have v := h.known.fragment.inside 0 (Nat.zero_le _)
    (by have := h.positive; have := h.within; omega)
  simp only [Nat.add_zero] at v
  have f : (d.op.slots d.base d.owner)[0]? = some (d.mark d.a) := v
  rw [op,e] at f
  rw [tickAt,← Option.some.inj f]
  simp [tick,Slot.cost]

theorem Core.elapsed_tick (h : d.Core) (b : i ≤ d.op.width) :
    d.tickAt d.a + d.elapsed i = start d.w d.o d.rev (d.base+i) := by
  rw [h.zero_tick,elapsed,Nat.add_sub_of_le]
  by_cases y : i = 0
  · simp [y]
  have := h.known.limit
  have : 0 < d.op.width := h.known.batch.pos
  exact (start_lt (show d.base < d.base+i by omega)
    (show d.base+i < minority d.w by omega) d.o d.rev).le

theorem Core.elapsed_lt (h : d.Core) (l : i < j) (b : j ≤ d.op.width) :
    d.elapsed i < d.elapsed j := by
  have := h.known.limit
  have : 0 < d.op.width := h.known.batch.pos
  have := start_lt (show d.base+i < d.base+j by omega)
    (show d.base+j < minority d.w by omega) d.o d.rev
  have := h.elapsed_tick (l.le.trans b)
  have := h.elapsed_tick b
  omega

theorem Core.elapsed_even (h : d.Core) (b : i ≤ d.op.width) : d.elapsed i % 2 = 0 := by
  have := h.known.limit
  have : 0 < d.op.width := h.known.batch.pos
  have := start_color (show d.base+i < minority d.w by omega) d.o d.rev
  have := start_color (show d.base < minority d.w by omega) d.o d.rev
  unfold elapsed
  omega

theorem Core.elapsed_short (h : d.Core) (l : i < d.op.width)
    (e : short (entry d.stock (d.base+i))) : d.elapsed (i+1) = d.elapsed i+2 := by
  have := h.known.limit
  have := (short_gap (show d.base+i < minority d.w-1 by omega) d.o d.rev).mp e
  rw [Nat.add_assoc] at this
  have := h.elapsed_tick l.le
  have := h.elapsed_tick (show i+1 ≤ d.op.width by omega)
  omega

theorem Compact.duration (s : d.Compact) (h : d.Core) :
    d.localBoard.duration = d.elapsed d.op.width := by
  obtain ⟨a,b⟩ := s.closing h
  have v := h.known.live.duration
  rw [show d.tickAt d.z = start d.w d.o d.rev (d.base+d.op.width) by
    simp [tickAt,tick,a,b,Slot.cost]] at v
  exact Nat.add_left_cancel (v.trans (h.elapsed_tick le_rfl).symm)

theorem Compact.elapsed_bound (s : d.Compact) (h : d.Core) (b : i ≤ d.op.width) :
    d.elapsed i ≤ d.localBoard.duration := by
  rw [s.duration h]
  rcases b.eq_or_lt with rfl|l
  · exact le_rfl
  exact (h.elapsed_lt l le_rfl).le

theorem Compact.original_H (s : d.Compact) (h : d.Core) (b : i ≤ d.op.width) :
    d.localBoard.H (d.elapsed i) := by
  rw [h.known.hydro _ (s.elapsed_bound h b),h.elapsed_tick b]
  have := h.known.limit
  have : 0 < d.op.width := h.known.batch.pos
  have p := original (source_lt (show d.base+i < minority d.w by omega) d.rev) d.o
  have := period_long d.w
  unfold start orient
  split
  · rw [Nat.sub_sub_self (le_trans p.1.le (by omega))]
    exact p.2.2
  exact p.2.2

theorem Compact.pin_time (s : d.Compact) (h : d.Core) (l : i < d.width)
    (u : d.op.survivors[i]? = some j) : d.localBoard.time i = d.elapsed j := by
  have x := h.known.fragment.inside i l.le (by rw [Nat.zero_add,← s.full]; exact l)
  have b := (List.getElem?_eq_some_iff.mp u).choose
  rw [Nat.zero_add,group,Action.slots,List.getElem?_append_left (by simpa using b),
      List.getElem?_map,u,Option.map_some] at x
  have r := (Action.mem_survivors _).mp (List.mem_of_getElem? u)
  have z := h.known.marker_time l.le
  rw [show d.tickAt (d.a+i) = start d.w d.o d.rev (d.base+j) by
    rw [tickAt,← Option.some.inj x]; simp [tick,Slot.cost]] at z
  exact Nat.add_left_cancel (z.trans (h.elapsed_tick r.1.le).symm)

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
