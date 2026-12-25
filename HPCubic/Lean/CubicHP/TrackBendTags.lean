module

public import CubicHP.TrackSingleBend

/-! All remaining two-gap stems end with the same deletion and
optional direct credit. Here the first version has one raised pair. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Opt Slide Single
noncomputable section

def lastCheck (k : ℕ) :=
  let r := recipe k
  8 < k ∧ (masks k).length = 3 ∧ r.deleted = [1] ∧ r.padLong = false ∧
    (r.direct → Only (entry (masks k) 2) Outgoing)

instance (k : ℕ) : Decidable (lastCheck k) := by
  unfold lastCheck; dsimp only; infer_instance

def singleBends := [126,127,132,133]

def bendCheck (k : ℕ) :=
  let ms := masks k
  let first := decide (k = 132 ∨ k = 133)
  lastCheck k ∧ Only (entry ms 1) (fun i => InteriorHit i ∧ Outgoing i) ∧
    (first → Only (entry ms 0) (fun i => Immediate i ∧ ¬short i)) ∧
    (recipe k).bonus = 3+first.toNat

instance (k : ℕ) : Decidable (bendCheck k) := by
  unfold bendCheck; dsimp only; infer_instance

theorem bend_masks : singleBends.all (fun k => decide (bendCheck k)) := by decide +kernel

namespace Job
variable {d : Job}

theorem Core.last_facts (h : d.Core) (a : lastCheck d.op.code) :
    8 < d.op.code ∧ d.SingleDrop ∧ (d.op.rule.direct → Outgoing (d.letterAt 2)) := by
  obtain ⟨b,w,u,p,l⟩ := a
  rw [h.known.mask_size b] at w
  exact ⟨b,⟨w,u,p⟩,fun e => h.known.only b (by omega) (l e)⟩

def singlePlan (d : Job) :=
  Board.withLadder 1 (d.elapsed 2) (d.elapsed 3)
    (singleBend (d.elapsed 1) (d.hitAt 1 1) (d.elapsed 2))

theorem Tile.bend_paid (s : d.Tile) (h : d.Core) (k : d.op.code ∈ singleBends) :
    d.localBoard.Draw d.free d.singlePlan := by
  have a : bendCheck d.op.code := of_decide_eq_true (List.all_eq_true.mp bend_masks _ k)
  obtain ⟨g,q,v,c⟩ := a
  obtain ⟨b,cut,r⟩ := h.last_facts g
  have w := cut.size
  have l : 1 < d.op.width := by omega
  obtain ⟨e,f⟩ := h.known.only (P := fun i => InteriorHit i ∧ Outgoing i) b l q
  obtain ⟨u,y,o,x,m,_⟩ := s.turn_marks h w
  have j := s.compact.first_hit h l e
  have t : OneBend (d.elapsed 1) (d.hitAt 1 1) (d.elapsed 2) :=
    ⟨u,y,j.enter,j.odd,j.exit,o⟩
  refine s.ladder_two h cut (t.paid (decide (d.op.code = 132 ∨ d.op.code = 133))
    x m j.letter (s.compact.prior_H h l f).2 ?_) _ r ?_
  · intro p
    obtain ⟨a,z⟩ := h.known.only (P := fun i => Immediate i ∧ ¬short i)
      b (by omega : 0 < d.op.width) (v p)
    have t : d.elapsed 0+4 ≤ d.elapsed 1 := h.long_time (by omega) z
    exact ⟨by omega,by simpa only [elapsed_zero] using s.compact.next_H h (by omega) a⟩
  rw [Recipe.gross,Action.rule,c]

end Job
end
end CubicHP.Ratio.Frontier.Interval.Edit
