module

public import CubicHP.SwitchSplit

/-! Local run length conditions sufficient to pay every switch.
The only information linking successive switches is the singleton
flag of the preceding target and the direct bit used for placement. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier
noncomputable section
open Circle LocalPlan

structure Widths (p : ℕ → Prop) (L j d : ℕ) (z : Pair) : Prop where
  two : j+2 < L → ¬p (j+2) → 2 ≤ z.2.val
  three : j+3 < L → ¬p (j+2) → ¬p (j+3) → 4 ≤ z.2.val
  sites : 0 < j → p (j-1) → 2 ≤ z.1.val
  history : d < 2 → singleton p j

variable {p : ℕ → Prop} {w : Word} {L j d k : ℕ} {z : Pair} {rev : Bool}

theorem Widths.pay (a : Widths p L j d z) : bill p L j ≤ cost d z := by
  unfold bill
  split
  · split
    · rename_i b
      have x := a.two b.1 b.2
      split
      · rename_i c
        have y := a.three c.1 b.2 c.2.1
        have t := a.sites c.2.2.1 c.2.2.2.1
        have u : ¬d < 2 := fun h => c.2.2.2.2 (a.history h)
        unfold cost
        split_ifs <;> omega
      unfold cost
      split_ifs <;> omega
    unfold cost
    split_ifs <;> decide
  exact Nat.zero_le _

def AtSwitch (w : Word) (rev : Bool) (d k : ℕ) (z : Pair) :=
  let j := origin w k
  if rev then left w ≤ j ∧ Widths (opposite w) (right w) (size w-2-j) d z
  else j < left w ∧ Widths (primary w) (left w) j d z

theorem AtSwitch.pay (a : AtSwitch w rev d k z) : fee w k ≤ cost d z := by
  cases rev
  · simp only [AtSwitch,Bool.false_eq_true,↓reduceIte] at a
    simp only [fee,ite_eq_left a.1]
    exact a.2.pay
  simp only [AtSwitch,↓reduceIte] at a
  simp only [fee,ite_eq_right (not_lt.mpr a.1)]
  exact a.2.pay

inductive Sequence (w : Word) (rev : Bool) : ℕ → List ℕ → List Pair → Prop
  | nil (d : ℕ) : Sequence w rev d [] []
  | cons {d k z ks zs} : AtSwitch w rev d k z → Sequence w rev (next z) ks zs →
      Sequence w rev d (k::ks) (z::zs)

theorem Sequence.covers {ks : List ℕ} {zs : List Pair} (a : Sequence w rev d ks zs) :
    (ks.map (fee w)).sum ≤ charge d zs := by
  induction a with
  | nil => exact le_rfl
  | cons h _ ih =>
    rw [List.map_cons,List.sum_cons,charge]
    exact Nat.add_le_add h.pay ih

def Segment.ReadsGroup (s : Segment) (w : Word) (r : ℕ) :=
  ∃ ks, ks.Perm (group w r).toList ∧ Sequence w s.rev s.hist ks s.runs

theorem Segment.ReadsGroup.bound {s : Segment} {r : ℕ} (h : s.ReadsGroup w r) :
    Frontier.due w r ≤ s.price := by
  obtain ⟨ks,a,b⟩ := h
  have e := b.covers
  rw [(a.map (fee w)).sum_eq,Finset.sum_map_toList] at e
  exact e

structure Readings (w : Word) (f : Lines) : Prop where
  blocks : ∃ s : ℕ → Segment, (∀ r ≤ 2, (s r).ReadsGroup w r) ∧
    ∀ i j, Placed i j [s 0,s 1,s 2] (f i j)

theorem Readings.sections {f : Lines} (a : Readings w f) : Sections w f := by
  obtain ⟨s,b,c⟩ := a.blocks
  exact ⟨s,fun r h => (b r h).bound,c⟩

end
end CubicHP.Ratio.Frontier
