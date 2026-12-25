module

public import CubicHP.TrackExchangeTime

/-! Establish the two alternatives for earning four contacts,
and the conjunction needed for five, by checking the masks. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Opt
noncomputable section

def Only (m : ℕ) (P : ℕ → Prop) := ∀ j : Fin 19, Hit m j.val → P j.val
instance (m : ℕ) (P : ℕ → Prop) [DecidablePred P] : Decidable (Only m P) := by
  unfold Only Hit; infer_instance

def paired := [109,110,140,148,149,150,151]
def LaterHit (x : ℕ) := x = 5 ∨ x = 15
def Usable (x : ℕ) := InteriorHit x ∨ LaterHit x
instance (x : ℕ) : Decidable (LaterHit x) := by unfold LaterHit; infer_instance
instance (x : ℕ) : Decidable (Usable x) := by unfold Usable; infer_instance

def pairCheck (k : ℕ) :=
  let r := recipe k
  let ms := masks k
  let a := entry ms 0
  let b := entry ms 1
  let e := entry ms 2
  8 < k ∧ ms.length = 3 ∧ r.deleted = [1] ∧ r.direct = false ∧
  (r.padLong = true ∨ e = 2) ∧ Only a Usable ∧ Only b (fun x => ¬short x) ∧
  ((Only b Usable ∧ (r.gross = 4 ∨ Only e Immediate ∧ r.gross = 5)) ∨
    (Only e Immediate ∧ r.gross = 4))

instance (k : ℕ) : Decidable (pairCheck k) := by
  unfold pairCheck; dsimp only; infer_instance

set_option maxHeartbeats 1600000 in
theorem pair_masks : paired.all (fun k => decide (pairCheck k)) := by decide +kernel

namespace Job
variable {d : Job}

theorem Known.only {r i : ℕ} {P : ℕ → Prop} (h : d.Known r)
    (b : 8 < d.op.code) (l : i < d.op.width) (p : Only (entry (masks d.op.code) i) P) :
    P (d.letterAt i) :=
  p ⟨_,Nat.lt_succ_of_le (row_small d.w d.o d.rev _)⟩ (h.hit b l)

structure PairFacts (d : Job) : Prop where
  reset : d.TurnReset
  first : Usable (d.letterAt 0)
  long : ¬short (d.letterAt 1)
  gain :
    (Usable (d.letterAt 1) ∧ (d.op.rule.gross = 4 ∨
      Immediate (d.letterAt 2) ∧ d.op.rule.gross = 5)) ∨
    (Immediate (d.letterAt 2) ∧ d.op.rule.gross = 4)

theorem Core.pair_facts (h : d.Core) (e : d.op.code ∈ paired) : d.PairFacts := by
  have t : pairCheck d.op.code := of_decide_eq_true (List.all_eq_true.mp pair_masks _ e)
  unfold pairCheck at t
  dsimp only at t
  obtain ⟨b,w,u,v,x,a,l,y⟩ := t
  rw [h.known.mask_size b] at w
  refine ⟨⟨w,u,v,x.imp_right (h.known.label_one b (by omega))⟩,
    h.known.only b (by omega) a,h.known.only (P := fun j => ¬short j) b (by omega) l,?_⟩
  rcases y with ⟨m,g|⟨n,g⟩⟩|⟨n,g⟩
  · exact .inl ⟨h.known.only b (by omega) m,.inl g⟩
  · exact .inl ⟨h.known.only b (by omega) m,.inr ⟨h.known.only b (by omega) n,g⟩⟩
  exact .inr ⟨h.known.only b (by omega) n,g⟩

end Job
end
end CubicHP.Ratio.Frontier.Interval.Edit
