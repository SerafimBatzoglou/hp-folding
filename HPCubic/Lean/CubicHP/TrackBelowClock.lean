module

public import CubicHP.TrackRearPattern

/-! The first two original gaps suffice for both the rear padding
family and the long delay family when the initial gap is long. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Opt Slide
noncomputable section

variable {d : Job}

theorem Known.tail_zero {r : ℕ} (h : d.Known r) (l : 2 ≤ d.width)
    (f : d.op.rule.direct = false) (m : d.op.rule.anchor = 1) :
    (d.localBoard.tail 2).charge = 0 := by
  have fixed : ∀ i, 2 ≤ i → i ≤ d.width → d.localBoard.due i = d.localBoard.due 2 := by
    intro i b
    induction i,b using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ i b ih =>
      intro w
      have a := h.only_main f (show i < d.width by omega) (by omega)
      rw [Board.part_charge _ (by omega)] at a
      have v := h.live.ok.mono (show i ≤ i+1 by omega) w
      have := ih (by omega)
      omega
  change (d.localBoard.part 2 d.width).charge = 0
  rw [Board.part_charge _ l,fixed d.width l le_rfl,Nat.sub_self]

theorem Core.below (h : d.Core) (room : 2 ≤ d.width) (extent : 2 ≤ d.op.width)
    (ts : ∀ i ≤ 2, d.tickAt d.a + d.localBoard.time i = start d.w d.o d.rev (d.base+i))
    (real : ∀ i ≤ 2, (d.mark (d.a+i)).dummy = false)
    (long : ¬short (entry d.stock d.base))
    (mid : InteriorHit (entry d.stock (d.base+1))) (small : d.op.rule.gross ≤ 2) :
    d.localBoard.Below (d.cornerTime 1) := by
  have x := ts 0 (by decide)
  rw [Nat.add_zero,h.known.live.ok.first,Nat.add_zero] at x
  have y := ts 1 (by decide)
  have z := ts 2 le_rfl
  have l := h.known.limit
  have g : d.base < minority d.w - 1 := by omega
  have a := spacing g d.o d.rev
  have b := mt (short_gap g d.o d.rev).mpr long
  have e := h.known.live.ok.even 1 (le_trans (by decide : 1 ≤ 2) room)
  have u := h.known.live.ok.even 2 room
  obtain ⟨p,q,r,s⟩ := inner_delay (i := d.o) (j := d.rev)
    (show d.base+1 < minority d.w-1 by omega) mid
  change 3 ≤ d.cornerTime 1 at p
  change start d.w d.o d.rev (d.base+1) + d.cornerTime 1 + 3 ≤
    start d.w d.o d.rev (d.base+2) at q
  change d.cornerTime 1 % 2 = 1 at r
  refine ⟨⟨by omega,by omega,by omega,e,by omega,by omega⟩,
    h.known.marker_H (by omega : 1 ≤ d.width) (real 1 (by decide)),?_,
    h.known.marker_H room (real 2 le_rfl),le_trans h.known.gross small⟩
  have k : d.localBoard.time 1 + d.cornerTime 1 ≤ d.localBoard.time 2 := by omega
  rw [h.known.hydro _ (le_trans k (h.known.live.ok.le room le_rfl)),← Nat.add_assoc,y]
  exact s

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
