module

public import CubicHP.TrackDoubleBend

/-! Read both later H's and select the first elbow by its actual label. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Opt Slide Single
noncomputable section

def doubleBends := [128,129,130,131]

def elbowLabels : List ℕ := [2,3,5,13,15]

def doubleCheck (k : ℕ) :=
  let ms := masks k
  let first := decide (k = 128 ∨ k = 129)
  lastCheck k ∧ Only (entry ms 1) (fun i => InteriorHit i ∧ i ∈ [3,5,13,15,17,18]) ∧
    (first → Only (entry ms 0) (fun i => i ∈ elbowLabels)) ∧
    (recipe k).bonus = 2+first.toNat

instance (k : ℕ) : Decidable (doubleCheck k) := by
  unfold doubleCheck; dsimp only; infer_instance

theorem double_masks : doubleBends.all (fun k => decide (doubleCheck k)) := by decide +kernel

namespace Job
variable {d : Job}

def elbowTime (d : Job) :=
  if d.letterAt 0 ∈ elbowLabels then d.selected 0-1 else 2

def doublePlan (d : Job) :=
  Board.withLadder 1 (d.elapsed 2) (d.elapsed 3)
    (doubleBend d.elbowTime (d.elapsed 1) (d.hitAt 1 1) (d.hitAt 1 2) (d.elapsed 2))

theorem Tile.elbow (s : d.Tile) (h : d.Core) (l : 0 < d.op.width) :
    0 < d.elbowTime ∧ d.elbowTime%2 = 0 ∧ (d.elapsed 1 ≠ 2 → d.elbowTime < d.elapsed 1) ∧
    (d.letterAt 0 ∈ elbowLabels →
      d.elbowTime+4 ≤ d.elapsed 1 ∧ d.localBoard.H (d.elbowTime+1)) := by
  unfold elbowTime
  split <;> rename_i v
  · have p : Usable (d.letterAt 0) := by
      simp only [elbowLabels,List.mem_cons,List.not_mem_nil,or_false] at v
      rcases v with e|e|e|e|e <;> rw [e] <;> decide
    obtain ⟨a,b,c,r⟩ := s.compact.selected_hit h l p
    change d.selected 0+3 ≤ d.elapsed 1 at b
    exact ⟨by omega,by omega,by omega,fun _ => ⟨by omega,by
      rw [Nat.sub_add_cancel (by omega)]; exact r⟩⟩
  have q : d.elapsed 0+2 ≤ d.elapsed 1 := h.elapsed_gap l
  exact ⟨by decide,by decide,by omega,fun e => (v e).elim⟩

theorem Tile.double_paid (s : d.Tile) (h : d.Core) (k : d.op.code ∈ doubleBends) :
    d.localBoard.Draw d.free d.doublePlan := by
  have a : doubleCheck d.op.code := of_decide_eq_true (List.all_eq_true.mp double_masks _ k)
  obtain ⟨g,q,v,c⟩ := a
  obtain ⟨b,cut,r⟩ := h.last_facts g
  have w := cut.size
  have l : 1 < d.op.width := by omega
  have j : 0 < d.op.width := by omega
  obtain ⟨e,f⟩ := h.known.only (P := fun i => InteriorHit i ∧ i ∈ [3,5,13,15,17,18]) b l q
  obtain ⟨u,y,o,_,m,_⟩ := s.turn_marks h w
  have p := s.compact.first_hit h l e
  obtain ⟨i,t⟩ := s.compact.second_hit h l f
  have a : TwoBend (d.elapsed 1) (d.hitAt 1 1) (d.hitAt 1 2) (d.elapsed 2) :=
    ⟨u,y,p.enter,p.odd,t,i.odd,i.exit,o⟩
  obtain ⟨x,z,n,good⟩ := s.elbow h j
  refine s.ladder_two h cut (a.paid (decide (d.op.code = 128 ∨ d.op.code = 129))
    x z n m p.letter i.letter (fun flag =>
      good (h.known.only (P := fun i => i ∈ elbowLabels) b j (v flag)))) _ r ?_
  rw [Recipe.gross,Action.rule,c]

end Job
end
end CubicHP.Ratio.Frontier.Interval.Edit
