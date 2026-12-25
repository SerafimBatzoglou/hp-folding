module

public import CubicHP.TrackPadPattern

/-! Uniform reset for a complete move without deletions. In both
the padded and unpadded cases the next edited gap has length two. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Opt
noncomputable section

variable {d : Job} {i : ℕ}

theorem long_eq (d : Job) :
    d.op.long = !(short (entry d.stock (d.base+(d.op.width-1)))) := by
  change (!short (entry (d.stock.drop d.base) (d.op.width-1))) = _
  simp only [entry,List.getElem?_drop]

theorem slots_eq (u : d.op.rule.deleted = []) :
    d.group = ((List.range d.op.width).map fun j =>
      (⟨d.base+j,d.owner,false,d.op.credit j⟩ : Slot)) ++
        if d.op.rule.padLong && d.op.long then
          [⟨d.base+(d.op.width-1),d.owner,true,0⟩] else [] := by
  simp [group,Action.slots,Action.survivors,u]

namespace Compact
variable (v : d.Compact) (h : d.Core) (u : d.op.rule.deleted = [])
include v u

theorem retained : d.op.width ≤ d.width := by
  rw [v.full,slots_eq u,List.length_append,List.length_map,List.length_range]
  omega

include h

theorem real (l : i < d.op.width) :
    (d.mark (d.a+i)).rank = d.base+i ∧ (d.mark (d.a+i)).dummy = false := by
  have x := v.retained u
  have y := h.known.fragment.inside i (by omega) (by rw [← v.full]; omega)
  rw [Nat.zero_add,slots_eq u,List.getElem?_append_left (by simpa using l),
    List.getElem?_map,List.getElem?_range l,Option.map_some] at y
  rw [← Option.some.inj y]
  exact ⟨rfl,rfl⟩

theorem real_time (l : i < d.op.width) :
    d.tickAt d.a + d.localBoard.time i = start d.w d.o d.rev (d.base+i) := by
  obtain ⟨f,g⟩ := v.real h u l
  rw [h.known.marker_time (le_trans l.le (v.retained u))]
  simp [tickAt,tick,f,g,Slot.cost]

theorem reset_clock (s : d.op.rule.padLong = true ∨
    short (entry d.stock (d.base+(d.op.width-1)))) :
    d.localBoard.time d.op.width = d.localBoard.time (d.op.width-1) + 2 := by
  have y := v.retained u
  have p : 0 < d.op.width := h.known.batch.pos
  have a := v.real_time h u (show d.op.width-1 < d.op.width by omega)
  have b := h.known.marker_time y
  by_cases g : short (entry d.stock (d.base+(d.op.width-1)))
  · have f : d.width = d.op.width := by
      rw [v.full,slots_eq u,long_eq,g]
      simp
    have t := v.closing h
    have c : d.tickAt (d.a+d.op.width) = start d.w d.o d.rev (d.base+d.op.width) := by
      rw [show d.a+d.op.width=d.z by have := h.known.live.add_width; omega]
      simp [tickAt,tick,t.1,t.2,Slot.cost]
    have n := h.known.limit
    have m := (short_gap (show d.base+(d.op.width-1) < minority d.w-1 by omega)
      d.o d.rev).mp g
    rw [show d.base+(d.op.width-1)+1=d.base+d.op.width by omega] at m
    omega
  have r : (d.op.rule.padLong && d.op.long) = true := by
    rw [s.resolve_right g,long_eq,Bool.eq_false_iff.mpr g]
    rfl
  have x : d.op.width < d.group.length := by rw [slots_eq u,ite_eq_left r]; simp
  have t := h.known.fragment.inside d.op.width y (by rwa [Nat.zero_add])
  rw [Nat.zero_add,slots_eq u,ite_eq_left r,
    List.getElem?_append_right (by simp),List.length_map,List.length_range,Nat.sub_self] at t
  have e : d.mark (d.a+d.op.width) =
      ⟨d.base+(d.op.width-1),d.owner,true,0⟩ := (Option.some.inj t).symm
  have c : d.tickAt (d.a+d.op.width) =
      start d.w d.o d.rev (d.base+(d.op.width-1))+2 := by rw [tickAt,e]; rfl
  omega

end Compact
end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
