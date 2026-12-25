module

public import CubicHP.TrackJoinEnd

/-! A single deletion at offset one, without a dummy. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Slide Opt
noncomputable section

structure Skip (d : Job) : Prop where
  deleted : d.op.rule.deleted = [1]
  plain : d.op.rule.padLong = false
  width : 3 ≤ d.op.width

namespace Skip
variable {d : Job} (p : d.Skip)
include p

theorem front :
    d.op.survivors = 0 :: (List.range (d.op.width-2)).map (fun x => 2+x) := by
  have z := p.width
  rw [Action.survivors,p.deleted,show d.op.width = 2+(d.op.width-2) by omega,
    List.range_add,List.filter_append,show 2+(d.op.width-2)-2 = d.op.width-2 by omega]
  have f : ((List.range (d.op.width-2)).map (fun x => 2+x)).filter
      (fun j => ![1].contains j) = (List.range (d.op.width-2)).map (fun x => 2+x) := by
    apply List.filter_eq_self.mpr
    intro x e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    simp; omega
  rw [f]
  rfl

theorem shape :
    d.group = d.op.survivors.map fun j =>
      (⟨d.base+j,d.owner,false,d.op.credit j⟩ : Slot) := by
  simp [group,Action.slots,p.plain]

theorem length : d.group.length = d.op.width-1 := by
  rw [p.shape,p.front,List.length_map,List.length_cons,List.length_map,List.length_range]
  have := p.width
  omega

theorem pins (h : d.Core) {i : ℕ} (l : i < d.width) :
    (d.mark (d.a+i)).rank = d.base+(if i=0 then 0 else i+1) ∧
      (d.mark (d.a+i)).dummy = false := by
  have b := h.within
  rw [p.length] at b
  have s := h.known.fragment.inside i l.le (by rw [Nat.zero_add,p.length]; omega)
  rw [Nat.zero_add,p.shape,List.getElem?_map,p.front] at s
  cases i with
  | zero =>
    change some _ = some _ at s
    rw [← Option.some.inj s]
    exact ⟨rfl,rfl⟩
  | succ i =>
    rw [List.getElem?_cons_succ,List.getElem?_map,List.getElem?_range (by omega),
      Option.map_some,Option.map_some] at s
    rw [← Option.some.inj s]
    exact ⟨by change d.base+(2+i) = d.base+(i+1+1); omega,rfl⟩

theorem time (h : d.Core) {i : ℕ} (l : i < d.width) :
    d.tickAt d.a + d.localBoard.time i =
      start d.w d.o d.rev (d.base+(if i=0 then 0 else i+1)) := by
  obtain ⟨f,g⟩ := p.pins h l
  rw [h.known.marker_time l.le]
  simp [tickAt,tick,f,g,Slot.cost]

end Skip
end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
