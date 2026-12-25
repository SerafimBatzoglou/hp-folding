module

public import CubicHP.TrackEntry

/-! Retained marker times and hydrophobicity in an unedited move,
including the closing marker owned by the next move. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Slide
noncomputable section

def Unedited (d : Job) := d.op.rule.deleted = [] ∧ d.op.rule.padLong = false

variable {d : Job} {i : ℕ}

theorem Unedited.group_eq (e : d.Unedited) :
    d.group = (List.range d.op.width).map fun j =>
      (⟨d.base+j,d.owner,false,d.op.credit j⟩ : Slot) := by
  simp [group,Action.slots,Action.survivors,e.1,e.2]

theorem Unedited.length (e : d.Unedited) : d.group.length = d.op.width := by
  rw [e.group_eq,List.length_map,List.length_range]

namespace Core
variable (h : d.Core)
include h

theorem positive : 1 ≤ d.width := by
  have := h.known.live.endpoints
  have := h.known.live.add_width
  omega

theorem within : d.width ≤ d.group.length := by
  simpa only [Nat.zero_add] using h.known.fragment.bound

theorem right_free : d.width = d.group.length ∨ d.free = true := by
  have u := h.known.fragment.right
  rw [Nat.zero_add] at u
  rcases u with v|v
  · exact Or.inl v
  right
  change (true && decide (d.z = d.n-1)) = true
  simp [v]

theorem pins (e : d.Unedited) (l : i ≤ d.width) :
    (d.mark (d.a+i)).rank = d.base+i ∧ (d.mark (d.a+i)).dummy = false := by
  have b := h.within
  rw [e.length] at b
  rcases (l.trans b).eq_or_lt with u|u
  · have f := h.known.fragment.finish (by rw [Nat.zero_add,e.length]; omega)
    rw [show d.a+i=d.z by have := h.known.live.add_width; omega,u]
    exact ⟨f.1,f.2.1⟩
  have f := h.known.fragment.inside i l (by rw [Nat.zero_add,e.length]; exact u)
  rw [Nat.zero_add,e.group_eq,List.getElem?_map,List.getElem?_range u,Option.map_some] at f
  rw [← Option.some.inj f]
  exact ⟨rfl,rfl⟩

theorem tick_eq (e : d.Unedited) (l : i ≤ d.width) :
    d.tickAt (d.a+i) = start d.w d.o d.rev (d.base+i) := by
  obtain ⟨a,b⟩ := h.pins e l
  simp [tickAt,tick,a,b,Slot.cost]

theorem time_eq (e : d.Unedited) (l : i ≤ d.width) :
    d.tickAt d.a + d.localBoard.time i = start d.w d.o d.rev (d.base+i) :=
  (h.known.marker_time l).trans (h.tick_eq e l)

theorem reset (e : d.Unedited) (s : Short (Opt.entry d.atoms (d.op.width-1))) :
    d.localBoard.ResetEnd d.free := by
  rcases h.right_free with v|v
  · rw [e.length] at v
    have u : 0 < d.op.width := h.known.batch.pos
    have l := h.known.limit
    have g : d.base + (d.op.width-1) < minority d.w-1 := by omega
    rw [d.atom_eq (by omega)] at s
    have x := (short_gap g d.o d.rev).mp (Opt.short_iff.mpr s)
    have a := h.time_eq e (show d.op.width-1 ≤ d.width by omega)
    have b := h.time_eq e (le_refl d.width)
    rw [show d.base+(d.op.width-1)+1=d.base+d.width by omega] at x
    right
    change d.localBoard.time d.width = d.localBoard.time (d.width-1) + 2
    rw [← v] at a x
    omega
  exact Or.inl v

end Core
end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
