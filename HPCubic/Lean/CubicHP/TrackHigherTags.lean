module

public import CubicHP.TrackHigherScore

/-! The first gap contains the H selected by the higher entrance. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Opt Slide
noncomputable section

def highers := [90,91]

def higherCheck (k : ℕ) :=
  let r := recipe k
  let ms := masks k
  let y := decide (k = 90)
  8 < k ∧ ms.length = 3 ∧ r.deleted = [1] ∧ r.padLong = false ∧
    Only (entry ms 0) Usable ∧ Only (entry ms 2) Immediate ∧ Only (entry ms 2) (fun j => ¬short j) ∧
    (y → Only (entry ms 2) Outgoing) ∧
    r.gross = 3+y.toNat

instance (k : ℕ) : Decidable (higherCheck k) := by
  unfold higherCheck; dsimp only; infer_instance

theorem higher_masks : highers.all (fun k => decide (higherCheck k)) := by decide +kernel

namespace Job
variable {d : Job}

theorem Tile.higher_paid (s : d.Tile) (h : d.Core) (k : d.op.code ∈ highers) :
    d.localBoard.Draw d.free (Board.higher (d.selected 0) (d.elapsed 1) (d.elapsed 2) (d.elapsed 3)) := by
  have t : higherCheck d.op.code := of_decide_eq_true (List.all_eq_true.mp higher_masks _ k)
  unfold higherCheck at t
  dsimp only at t
  obtain ⟨b,w,u,p,sel,a,l,v,g⟩ := t
  rw [h.known.mask_size b] at w
  have cut : d.SingleDrop := ⟨w,u,p⟩
  obtain ⟨z,m,n⟩ := s.two_gap h cut
  have r : 2 < d.op.width := by omega
  have f : Immediate (d.letterAt 2) := h.known.only b r a
  have j : ¬short (d.letterAt 2) := h.known.only (P := fun i => ¬short i) b r l
  obtain ⟨e,y,o,x,c,h₂⟩ := s.turn_marks h w
  have ins := s.compact.selected_hit h (by omega : 0 < d.op.width) (h.known.only b (by omega) sel)
  have base : Board.Returning (d.elapsed 1) (d.elapsed 2) (d.elapsed 3) :=
    ⟨e,y,h.elapsed_gap (by omega : 1 < d.op.width),o,h.long_time r j,h.elapsed_even (by omega)⟩
  have shape : Board.Higher (d.selected 0) (d.elapsed 1) (d.elapsed 2) (d.elapsed 3) :=
    ⟨base,by simpa only [elapsed_zero] using ins.enter,ins.odd,ins.exit⟩
  apply shape.draw h.known.live.ok _ z m n
  exact shape.wins (decide (d.op.code = 90)) x c h₂ ins.letter (s.compact.next_H h r f)
    (fun t => (s.compact.prior_H h r (h.known.only b r (v t))).2)
    (le_trans s.compact.charge g.le)

end Job
end
end CubicHP.Ratio.Frontier.Interval.Edit
