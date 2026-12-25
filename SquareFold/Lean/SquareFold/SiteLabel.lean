module

public import SquareFold.SiteHistory
public import SquareFold.ReplayPayment

/-! Translate the ten labels at a representative to actual steps
on one arm. Erasing a sign loses only a bonus, never a length. -/
@[expose] public section
namespace SquareFold.Drawing

theorem Chain.weaken {xs ys : Replay.Gaps} {d : ℤ} {A : ℤ → Prop}
    (h : Chain xs d A) (p : Replay.weak ys xs = true) : Chain ys d A := by
  induction h generalizing ys with
  | nil h =>
    cases ys with
    | nil => exact .nil h
    | cons => contradiction
  | @step n d a xs A start lo size mark _ ih =>
    cases ys with
    | nil => contradiction
    | cons m ys =>
      rw [Replay.weak,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at p
      rcases p with ⟨rfl|rfl,q⟩
      · exact .step start lo size mark (ih q)
      exact .step start (by omega) (by rw [show (n.natAbs:ℤ).natAbs=n.natAbs by omega]; exact size) (by intro; omega) (ih q)

end SquareFold.Drawing

namespace SquareFold.Sites
open Drawing SquareFold.Units
open Replay (label signed weak)

def extra (s : Finset ℤ) (a : ℤ) : ℤ := if a ∈ pairs s then 2 else 0

theorem extra_cases (s : Finset ℤ) (a : ℤ) :
    (extra s a=2 ∧ a ∈ pairs s) ∨ (extra s a=0 ∧ a ∉ pairs s) := by
  unfold extra
  split <;> simp_all

theorem tip_mem {s : Finset ℤ} {a : ℤ} (h : a ∈ heads s) : a+extra s a ∈ s := by
  rcases extra_cases s a with ⟨e,i⟩|⟨e,_⟩
  · rw [e]; exact finish i
  rw [e,add_zero]
  exact head_mem h

theorem tip_add (s : Finset ℤ) (a : ℤ) : tip s a = a+extra s a := by
  unfold tip extra
  split <;> simp

/-- The representative a is drawn at the lifted position x. -/
structure Head (s t : Finset ℤ) (a x : ℤ) (P : ℤ → Prop) : Prop where
  head : a ∈ heads s
  start : P x
  mate : a ∈ pairs s → P (x+2)
  front : a ∈ marks s t → P (x-1)
  back : a+2 ∈ marks s t → P (x+1)

/-- Advances measured from the previous tip u. In reversed mode
the next gap is odd, and the entry mark is discarded. -/
structure Entry (s : Finset ℤ) (a x u : ℤ) (p : ℕ) : Prop where
  same : p=0 → 2 ≤ x-u ∧ (x-u)%2=0 ∧ (a-2 ∈ s ↔ x-u=2)
  turn : p≠0 → 3 ≤ x-u ∧ (x-u)%2=1

variable {s t : Finset ℤ} {a x u : ℤ} {P : ℤ → Prop}

namespace Head

theorem end_hit (h : Head s t a x P) : P (x+extra s a) := by
  unfold extra
  split
  · exact h.mate ‹_›
  simpa using h.start

theorem tail (h : Head s t a x P) :
    Chain (label (Tag.code s t a)).tail (extra s a) (fun i => P (x+i)) := by
  rw [Replay.concrete h.head,List.tail_cons,extra]
  split
  · rename_i m
    refine Chain.step (d := 0) (a := 2) (by simpa using h.start) ?_ ?_ ?_
      (.nil (by simpa using h.mate m))
    · unfold Replay.signed; split <;> decide
    · unfold Replay.signed; split <;> exact ⟨le_rfl,rfl,fun _ => rfl⟩
    intro z
    unfold Replay.signed at z
    split at z
    · exact h.back ‹_›
    omega
  exact .nil (by simpa using h.start)

theorem plain_tail (h : Head s t a x P) :
    Chain (Replay.beginSide (Tag.code s t a)).tail (extra s a) (fun i => P (x+i)) := by
  apply h.tail.weaken
  have q : ∀ j : Tag.T, weak (Replay.beginSide j).tail (label j).tail = true := by decide +kernel
  exact q _

theorem enter {ds : Replay.Gaps} {r : ℤ} (h : Head s t a x P) (prev : P u)
    (en : Entry s a x u 0) (rest : Chain ds r (fun i => P (x+i))) :
    Chain (signed s t a (if a-2 ∈ s then 2 else 4) :: ds)
      (x+r-u) (fun i => P (u+i)) := by
  obtain ⟨lo,par,eq⟩ := en.same rfl
  rw [show x+r-u=(x-u)+r by omega]
  refine Chain.step (by simpa using prev) ?_ ?_ ?_ ?_
  · unfold Replay.signed; split_ifs <;> decide
  · by_cases short : a-2 ∈ s
    · have q := eq.mp short
      rw [ite_eq_left short,q]
      unfold Replay.signed
      split <;> exact ⟨le_rfl,rfl,fun _ => rfl⟩
    have long : x-u ≠ 2 := mt eq.mpr short
    have size : Size 4 (x-u) := ⟨by omega,par,by intro; omega⟩
    rw [ite_eq_right short]
    unfold Replay.signed
    split <;> exact size
  · intro z
    rw [show u+(x-u-1)=x-1 by omega]
    apply h.front
    unfold Replay.signed at z
    split_ifs at z <;> first | assumption | omega
  rw [show (fun i => P (u+(x-u+i)))=(fun i => P (x+i)) by
    funext i; rw [show u+(x-u+i)=x+i by omega]]
  exact rest

theorem advance (h : Head s t a x P) (prev : P u) (en : Entry s a x u 0) :
    Chain (label (Tag.code s t a)) (x+extra s a-u) (fun i => P (u+i)) := by
  have q := h.enter prev en h.tail
  rw [Replay.concrete h.head] at q ⊢
  exact q

theorem stop (h : Head s t a x P) (prev : P u) (en : Entry s a x u 0) :
    Chain [(label (Tag.code s t a)).headD 0] (x-u) (fun i => P (u+i)) := by
  have q := h.enter prev en (r := 0) (.nil (by simpa using h.start))
  rw [add_zero] at q
  rw [Replay.concrete h.head]
  exact q

end Head
end SquareFold.Sites
