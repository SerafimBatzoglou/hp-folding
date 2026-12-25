module

public import CubicHP.TrackFixed

/-! Close the one-interval outgoing route on real letters. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Weave
noncomputable section

variable {d : Job} {r q : ℕ} (h : d.Known r)
include h

theorem Known.starts_H (m : (d.mark d.a).dummy = false) : d.localBoard.H 0 := by
  rw [h.hydro 0 (Nat.zero_le _),Nat.add_zero]
  have p := h.live.endpoints
  have g := h.live.ordinary (p.1.trans p.2)
  change d.w[date d.w d.o d.rev (d.mark d.a)]? = some Letter.H
  rw [g.real m]
  exact (original (source_lt g.1 _) _).2.2

theorem Known.pay_direct (w : d.width = 1) (u : d.localBoard.charge = 1)
    (l : q < minority d.w-1) (e : Outgoing (Opt.entry d.stock q))
    (f : (d.mark d.a).rank = q) (m : (d.mark d.a).dummy = false)
    (g : (d.mark d.z).rank = q+1) (n : (d.mark d.z).dummy = false) :
    d.localBoard.Draw d.free (ladder d.localBoard.duration) := by
  have a : d.tickAt d.a = start d.w d.o d.rev q := by simp [tickAt,tick,f,Slot.cost,m]
  have z : d.tickAt d.z = start d.w d.o d.rev (q+1) := by simp [tickAt,tick,g,Slot.cost,n]
  have b := h.live.duration
  rw [a,z] at b
  have t : start d.w d.o d.rev q + 2 < start d.w d.o d.rev (q+1) := outgoing_long l e
  apply h.live.ok.direct w _ u (by omega) (h.starts_H m)
  rw [h.hydro _ (Nat.sub_le _ _),a,
    show start d.w d.o d.rev q + (d.localBoard.duration-1) =
      start d.w d.o d.rev (q+1)-1 by omega]
  exact outgoing_H l e

theorem Known.plain_paid (c : d.op.code = 120) :
    d.localBoard.Draw d.free (ladder d.localBoard.duration) := by
  obtain ⟨w,e⟩ := h.plain c
  have a : d.group = [⟨d.base,d.owner,false,1⟩] := by
    unfold group Action.slots Action.survivors Action.credit Action.rule
    rw [c,w]
    rfl
  have s := h.fragment.bound
  rw [a,List.length_singleton] at s
  have m := h.live.add_width
  have t := h.live.endpoints
  have b : d.width = 1 := by omega
  have y := h.fragment.inside 0 (by omega) (by rw [a,List.length_singleton]; omega)
  have p := h.fragment.finish (by rw [a,List.length_singleton]; omega)
  rw [a,show r = 0 by omega,Nat.add_zero,Nat.add_zero] at y
  have first : d.mark d.a = ⟨d.base,d.owner,false,1⟩ := (Option.some.inj y).symm
  rw [w] at p
  have u : d.localBoard.charge = 1 := by
    have v := h.live.active
    have j := h.charge
    rw [b,Finset.sum_range_one,billAt,Nat.add_zero,first] at j
    split at j
    · exact j
    omega
  have := h.limit
  exact h.pay_direct b u (by omega : d.base < minority d.w-1) e
    (by rw [first]) (by rw [first]) p.1 p.2.1

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
