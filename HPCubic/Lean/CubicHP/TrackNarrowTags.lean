module

public import CubicHP.TrackThirdProbe

/-! Attach the four-contact certificate to the physical row. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Opt Slide Elastic
noncomputable section

def narrowTags := [88,89,136,137]

def narrowCheck (k : ℕ) :=
  let ms := masks k
  lastCheck k ∧ Only (entry ms 0) (fun i => i ∈ [3,13,15]) ∧
    Only (entry ms 1) (fun i => i ∈ [3,13]) ∧ (recipe k).bonus = 4

instance (k : ℕ) : Decidable (narrowCheck k) := by
  unfold narrowCheck; dsimp only; infer_instance

theorem narrow_masks : narrowTags.all (fun k => decide (narrowCheck k)) := by decide +kernel

namespace Job
variable {d : Job} {i : ℕ}

def probeRank (d : Job) := if d.letterAt 0 = 15 then 2 else 1

def narrowPlan (d : Job) :=
  Board.withLadder 1 (d.elapsed 2) (d.elapsed 3)
    (narrowPath (d.hitAt 0 d.probeRank) (d.hitAt 0 (d.probeRank+1))
      (d.elapsed 1) (d.hitAt 1 1) (d.hitAt 1 2) (d.elapsed 2))

theorem Compact.hit_pair (s : d.Compact) (h : d.Core) (l : i < d.op.width)
    (v : d.letterAt i ∈ [3,13]) :
    d.Inset i (d.hitAt i 1) ∧ d.Inset i (d.hitAt i 2) ∧ d.hitAt i 1+2 ≤ d.hitAt i 2 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v
  exact ⟨s.first_hit h l (by rcases v with e|e <;> rw [e] <;> decide),
    s.second_hit h l (by rcases v with e|e <;> rw [e] <;> decide)⟩

theorem Compact.probe_pair (s : d.Compact) (h : d.Core) (l : 0 < d.op.width)
    (v : d.letterAt 0 ∈ [3,13,15]) :
    d.Inset 0 (d.hitAt 0 d.probeRank) ∧ d.Inset 0 (d.hitAt 0 (d.probeRank+1)) ∧
    d.hitAt 0 d.probeRank+2 ≤ d.hitAt 0 (d.probeRank+1) := by
  unfold probeRank
  split <;> rename_i z
  · exact ⟨(s.second_hit h l (by rw [z]; decide)).1,s.third_hit h l z⟩
  exact s.hit_pair h l (by simpa [z] using v)

theorem Tile.narrow_paid (s : d.Tile) (h : d.Core) (k : d.op.code ∈ narrowTags) :
    d.localBoard.Draw d.free d.narrowPlan := by
  have a : narrowCheck d.op.code := of_decide_eq_true (List.all_eq_true.mp narrow_masks _ k)
  obtain ⟨g,q,v,c⟩ := a
  obtain ⟨b,cut,r⟩ := h.last_facts g
  have w := cut.size
  have f := h.known.only (P := fun i => i ∈ [3,13,15]) b (by omega : 0 < d.op.width) q
  have j := h.known.only (P := fun i => i ∈ [3,13]) b (by omega : 1 < d.op.width) v
  obtain ⟨a,y,m⟩ := s.compact.probe_pair h (by omega) f
  obtain ⟨p,z,n⟩ := s.compact.hit_pair h (by omega) j
  obtain ⟨_,u,o,x,t,_⟩ := s.turn_marks h w
  have e : Narrow d.localBoard.H (d.hitAt 0 d.probeRank) (d.hitAt 0 (d.probeRank+1))
      (d.elapsed 1) (d.hitAt 1 1) (d.hitAt 1 2) (d.elapsed 2) :=
    ⟨x,⟨a.letter,y.letter,t,p.letter,z.letter⟩,
      ⟨by simpa only [elapsed_zero,Nat.zero_add] using a.enter,m,y.exit,p.enter,n,z.exit⟩,
      ⟨a.odd,y.odd,p.odd,z.odd⟩,u,o⟩
  refine s.ladder_two h cut e.paid _ r ?_
  rw [Recipe.gross,Action.rule,c]

end Job
end
end CubicHP.Ratio.Frontier.Interval.Edit
