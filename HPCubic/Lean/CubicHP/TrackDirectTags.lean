module

public import CubicHP.TrackDirectScore

/-! Four direct turns carry a charge for a long first interval.
For the last edge the probe and the outgoing H can pay separately. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Opt Slide
noncomputable section

def directs := [98,99,102,103,104,105,108,158]

def useSecond (k x : ℕ) := k = 158 ∨ LaterHit x ∨ (x = 18 ∧ (k = 98 ∨ k = 99))
instance (k x : ℕ) : Decidable (useSecond k x) := by unfold useSecond; infer_instance

def directLeft (k : ℕ) := decide (k ∈ [102,103,104,158])

def LastThree (k x : ℕ) :=
  Immediate x ∧ ¬short x ∧ (useSecond k x → x ∈ [5,15,18]) ∧
    (recipe k).gross ≤ 2+(directLeft k).toNat+(decide (useSecond k x)).toNat+
      (decide (Outgoing x)).toNat
instance (k x : ℕ) : Decidable (LastThree k x) := by unfold LastThree; infer_instance

def directCheck (k : ℕ) :=
  let r := recipe k
  let ms := masks k
  8 < k ∧ r.padLong = false ∧ entry ms 1 = 2 ∧
    (directLeft k → Only (entry ms 0) (fun x => Immediate x ∧ ¬short x)) ∧
    ((ms.length = 3 ∧ r.deleted = [1] ∧ Only (entry ms 2) (LastThree k)) ∨
     (ms.length = 4 ∧ r.deleted = [1,3] ∧ entry ms 2 = 2 ∧
        Only (entry ms 3) (fun x => Immediate x ∧ Outgoing x) ∧
        ¬useSecond k 1 ∧ r.gross = 5+(directLeft k).toNat))

instance (k : ℕ) : Decidable (directCheck k) := by
  unfold directCheck; dsimp only; infer_instance

set_option maxHeartbeats 800000 in
theorem direct_masks : directs.all (fun k => decide (directCheck k)) := by decide +kernel

namespace Job

def directTime (d : Job) :=
  if useSecond d.op.code (d.letterAt 2) then d.hitAt 2 2 else d.elapsed 2+3

def directPlan (d : Job) :=
  Board.directPath (d.elapsed 1) (d.elapsed 2) d.directTime d.localBoard.duration

structure DirectFacts (d : Job) : Prop where
  reset : d.letterAt 1 = 1
  first : directLeft d.op.code → Immediate (d.letterAt 0) ∧ ¬short (d.letterAt 0)
  plain : d.op.rule.padLong = false
  tail : (d.op.width = 3 ∧ d.op.rule.deleted = [1] ∧ LastThree d.op.code (d.letterAt 2)) ∨
    (d.op.width = 4 ∧ d.op.rule.deleted = [1,3] ∧ d.letterAt 2 = 1 ∧
      (Immediate (d.letterAt 3) ∧ Outgoing (d.letterAt 3)) ∧ ¬useSecond d.op.code 1 ∧
      d.op.rule.gross = 5+(directLeft d.op.code).toNat)

theorem Core.direct_facts {d : Job} (h : d.Core) (k : d.op.code ∈ directs) : d.DirectFacts := by
  have t : directCheck d.op.code := of_decide_eq_true (List.all_eq_true.mp direct_masks _ k)
  unfold directCheck at t
  dsimp only at t
  obtain ⟨b,p,a,x,r⟩ := t
  rw [h.known.mask_size b] at r
  have l : 2 < d.op.width := by rcases r with r|r <;> have := r.1 <;> omega
  refine ⟨h.known.label_one b (by omega) a,fun e => h.known.only
    (P := fun i => Immediate i ∧ ¬short i) b (by omega) (x e),p,?_⟩
  rcases r with ⟨w,c,y⟩|⟨w,c,y,f,g,z⟩
  · exact .inl ⟨w,c,h.known.only b l y⟩
  exact .inr ⟨w,c,h.known.label_one b l y,
    h.known.only (P := fun i => Immediate i ∧ Outgoing i) b (by omega) f,g,z⟩

end Job
end
end CubicHP.Ratio.Frontier.Interval.Edit
