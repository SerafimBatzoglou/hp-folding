module

public import CubicHP.TrackHookScore

/-! The central gap admits an interior H and the same two
outgoing tests as the return family. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Opt Slide
noncomputable section

def hooks := [112,113,114,115]

def hookCheck (k : ℕ) :=
  let r := recipe k
  let ms := masks k
  let x := decide (k = 114 ∨ k = 115)
  let y := decide (k = 115 ∨ k = 113)
  8 < k ∧ ms.length = 3 ∧ r.deleted = [1] ∧ r.padLong = false ∧
    Only (entry ms 1) Usable ∧ Only (entry ms 2) Immediate ∧ Only (entry ms 2) (fun j => ¬short j) ∧
    (x → Only (entry ms 1) Outgoing) ∧ (y → Only (entry ms 2) Outgoing) ∧
    r.gross = 3+x.toNat+y.toNat

instance (k : ℕ) : Decidable (hookCheck k) := by
  unfold hookCheck; dsimp only; infer_instance

theorem hook_masks : hooks.all (fun k => decide (hookCheck k)) := by decide +kernel

namespace Job
variable {d : Job}

theorem Tile.hook_paid (s : d.Tile) (h : d.Core) (k : d.op.code ∈ hooks) :
    d.localBoard.Draw d.free (Board.hookPath (d.elapsed 1) (d.selected 1) (d.elapsed 2) (d.elapsed 3)) := by
  have t : hookCheck d.op.code := of_decide_eq_true (List.all_eq_true.mp hook_masks _ k)
  unfold hookCheck at t
  dsimp only at t
  obtain ⟨b,w,u,p,sel,a,l,q,v,g⟩ := t
  rw [h.known.mask_size b] at w
  have cut : d.SingleDrop := ⟨w,u,p⟩
  obtain ⟨z,m,n⟩ := s.two_gap h cut
  have r : 2 < d.op.width := by omega
  have f : Immediate (d.letterAt 2) := h.known.only b r a
  have j : ¬short (d.letterAt 2) := h.known.only (P := fun i => ¬short i) b r l
  obtain ⟨e,y,o,x,c,h₂⟩ := s.turn_marks h w
  have ins := s.compact.selected_hit h (by omega : 1 < d.op.width) (h.known.only b (by omega) sel)
  have base : Board.Returning (d.elapsed 1) (d.elapsed 2) (d.elapsed 3) :=
    ⟨e,y,h.elapsed_gap (by omega : 1 < d.op.width),o,h.long_time r j,h.elapsed_even (by omega)⟩
  have shape : Board.Hooked (d.elapsed 1) (d.selected 1) (d.elapsed 2) (d.elapsed 3) :=
    ⟨base,ins.enter,ins.odd,ins.exit⟩
  apply shape.draw h.known.live.ok _ z m n
  exact shape.wins (decide (d.op.code = 114 ∨ d.op.code = 115))
    (decide (d.op.code = 115 ∨ d.op.code = 113)) x c h₂ ins.letter (s.compact.next_H h r f)
    (fun t => (s.compact.prior_H h (by omega : 1 < d.op.width)
      (h.known.only b (by omega) (q t))).2)
    (fun t => (s.compact.prior_H h r (h.known.only b r (v t))).2)
    (le_trans s.compact.charge g.le)

end Job
end
end CubicHP.Ratio.Frontier.Interval.Edit
