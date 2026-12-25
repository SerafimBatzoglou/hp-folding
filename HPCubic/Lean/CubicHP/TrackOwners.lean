module

public import CubicHP.TrackSchedule

/-! Split the canonical track at changes of optimizer move. Every
positive-charge part contains a retained anchor of its own move. -/
@[expose] public section
namespace CubicHP.Ratio
noncomputable section
open Slide

namespace Frontier.Interval.Edit
open Bands

def material (w : Word) (t u : Index) (o b : Bool) (i : ℕ) :=
  let c := chosen w t u
  (slot (calendar w t u) (c.pin o (c.along o b i))).2

def splitAt (w : Word) (t u : Index) (o b : Bool) (i : ℕ) :=
  decide ((material w t u o b (i-1)).owner ≠ (material w t u o b i).owner)

def sheet (w : Word) (t u : Index) (o b : Bool) := (chosen w t u).board w o b

def assemble (w : Word) (t u : Index) (F : Bool → Bool → Board.Plans) : Tracks :=
  fun o b => let s := sheet w t u o b
             s.plot (splitAt w t u o b) (s.fill (F o b))

def blocks (w : Word) (t u : Index) (F : Bool → Bool → Board.Plans) :=
  let c := chosen w t u
  candidate w t u (c.path w (c.install w (assemble w t u F)))

variable {w : Word} {t u : Index} {o b : Bool} {a z : ℕ}

theorem bonus_at (w : Word) (t u : Index) (o b : Bool) (i : ℕ) :
    (chosen w t u).owe o b i = (material w t u o b i).bonus := rfl

theorem one_owner (v : (sheet w t u o b).Block (splitAt w t u o b) a z)
    {i : ℕ} (l : a ≤ i) (r : i < z) :
    (material w t u o b i).owner = (material w t u o b a).owner := by
  induction i,l using Nat.le_induction with
  | base => rfl
  | succ i h ih =>
    have q : ¬splitAt w t u o b (i+1) = true := fun e =>
      v.gap _ (by omega) r (Or.inr (Or.inr e))
    simp [splitAt] at q
    exact q.symm.trans (ih (by omega))

theorem anchor (v : (sheet w t u o b).Block (splitAt w t u o b) a z)
    (p : 0 < ((sheet w t u o b).part a z).charge) :
    ∃ i, a ≤ i ∧ i < z ∧ 0 < i ∧ i+3 < (chosen w t u).n ∧
      (material w t u o b i).owner = (material w t u o b a).owner ∧
      0 < (material w t u o b i).bonus := by
  by_contra! e
  have all (j : ℕ) (l : a ≤ j) (r : j ≤ z) :
      (chosen w t u).bill o b j = (chosen w t u).bill o b a := by
    induction j,l using Nat.le_induction with
    | base => rfl
    | succ j h ih =>
      rw [Scene.bill_step,ih (by omega),bonus_at]
      split <;> rename_i x
      · have := e j h r x.1 x.2 (one_owner v h r)
        omega
      omega
  rw [Board.part_charge _ v.lt.le] at p
  change 0 < (chosen w t u).bill o b z - (chosen w t u).bill o b a at p
  rw [all _ v.lt.le le_rfl] at p
  omega

def BlocksReady : Prop :=
  ∀ t u, ∃ F : Word → Bool → Bool → Board.Plans,
    Cost.Plots (fun w => blocks w t u (F w)) ∧
    ∀ w, useCut w t u → ∀ o b, (sheet w t u o b).Active (splitAt w t u o b) true (F w o b)

theorem BlocksReady.canonical (r : BlocksReady) : CanonicalReady := by
  intro t u
  obtain ⟨F,p,d⟩ := r t u
  refine ⟨fun w => assemble w t u (F w),p,fun w h o b => ?_⟩
  have g := chosen_ok h
  exact g.canonical ((g.board_ok o b).fill (d w h o b))

end Frontier.Interval.Edit

theorem blocks_suffice (r : Frontier.Interval.Edit.BlocksReady) : Target :=
  canonical_suffices r.canonical

end
end CubicHP.Ratio
