module

public import CubicHP.TrackTwoGap

/-! Four masks select the same drawing and exactly the two
independent end conditions needed for the extra contacts. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Opt Slide
noncomputable section

def returns := [116,117,124,125]

def returnCheck (k : ℕ) :=
  let r := recipe k
  let ms := masks k
  let x := decide (k = 116 ∨ k = 117)
  let y := decide (k = 117 ∨ k = 125)
  8 < k ∧ ms.length = 3 ∧ r.deleted = [1] ∧ r.padLong = false ∧
    Only (entry ms 2) Immediate ∧ Only (entry ms 2) (fun j => ¬short j) ∧
    (x → Only (entry ms 1) Outgoing) ∧ (y → Only (entry ms 2) Outgoing) ∧
    r.gross = 2+x.toNat+y.toNat

instance (k : ℕ) : Decidable (returnCheck k) := by
  unfold returnCheck; dsimp only; infer_instance

theorem return_masks : returns.all (fun k => decide (returnCheck k)) := by decide +kernel

namespace Job
variable {d : Job}

theorem Tile.return_paid (s : d.Tile) (h : d.Core) (k : d.op.code ∈ returns) :
    d.localBoard.Draw d.free (Board.returning (d.elapsed 1) (d.elapsed 2) (d.elapsed 3)) := by
  have t : returnCheck d.op.code := of_decide_eq_true (List.all_eq_true.mp return_masks _ k)
  unfold returnCheck at t
  dsimp only at t
  obtain ⟨b,w,u,p,a,l,q,v,g⟩ := t
  rw [h.known.mask_size b] at w
  have cut : d.SingleDrop := ⟨w,u,p⟩
  obtain ⟨z,m,n⟩ := s.two_gap h cut
  have r : 2 < d.op.width := by omega
  have f : Immediate (d.letterAt 2) := h.known.only b r a
  have j : ¬short (d.letterAt 2) := h.known.only (P := fun i => ¬short i) b r l
  obtain ⟨e,y,o,x,c,h₂⟩ := s.turn_marks h w
  have shape : Board.Returning (d.elapsed 1) (d.elapsed 2) (d.elapsed 3) :=
    ⟨e,y,h.elapsed_gap (by omega : 1 < d.op.width),o,h.long_time r j,h.elapsed_even (by omega)⟩
  apply shape.draw h.known.live.ok _ z m n
  exact shape.wins (decide (d.op.code = 116 ∨ d.op.code = 117))
    (decide (d.op.code = 117 ∨ d.op.code = 125)) x c h₂ (s.compact.next_H h r f)
    (fun t => s.compact.prior_H h (by omega : 1 < d.op.width)
      (h.known.only b (by omega) (q t)))
    (fun t => (s.compact.prior_H h r (h.known.only b r (v t))).2)
    (le_trans s.compact.charge g.le)

end Job
end
end CubicHP.Ratio.Frontier.Interval.Edit
