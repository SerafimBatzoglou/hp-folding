module

public import HP3D.LayerOffers

/-! Both ordered matchings in COUPLED, with a direct cardinality
proof by injection. Edge i+1 joins gap i to gap i+1. -/
@[expose] public section
namespace HP3D.Scan
open Finset

abbrev Edges := ℕ → Bool
def gap (a : Gaps) (i : ℕ) := a[i]?.getD 1
def legal (a : Gaps) (i : ℕ) :=
  (gap a i = 0 ∧ 2 ≤ gap a (i+1)) ∨ (2 ≤ gap a i ∧ gap a (i+1) = 0)

instance (a : Gaps) (i : ℕ) : Decidable (legal a i) := by unfold legal; infer_instance

structure Matching (a : Gaps) (e : Edges) : Prop where
  zero : e 0 = false
  allowed : ∀ i, e (i+1) = true → legal a i
  separate : ∀ i, e i = true → e (i+1) = false

def left (a : Gaps) : Edges
  | 0 => false
  | i+1 => decide (legal a i) && !left a i

def right (a : Gaps) (n : ℕ) : Bool :=
  if h : n < a.length then
    match n with
    | 0 => false
    | i+1 => decide (legal a i) && !right a (i+2)
  else false
termination_by a.length - n
decreasing_by omega

variable {a : Gaps} {e : Edges} {i : ℕ}

theorem legal_bound (h : legal a i) : i+1 < a.length := by
  by_contra! t
  unfold legal gap at h
  rw [List.getElem?_eq_none t] at h
  simp at h

theorem left_eq (a : Gaps) (i : ℕ) :
    left a (i+1) = true ↔ legal a i ∧ left a i = false := by simp [left]

theorem right_eq (a : Gaps) (i : ℕ) :
    right a (i+1) = true ↔ legal a i ∧ right a (i+2) = false := by
  rw [right]
  split
  · simp
  next h => simp [show ¬legal a i from fun l => h (legal_bound l)]

theorem left_ok (a : Gaps) : Matching a (left a) where
  zero := rfl
  allowed i h := ((left_eq a i).mp h).1
  separate i t := by simp [left,t]

theorem right_ok (a : Gaps) : Matching a (right a) where
  zero := by rw [right]; split <;> rfl
  allowed i h := ((right_eq a i).mp h).1
  separate i t := by
    cases i with
    | zero => rw [right] at t; split at t <;> contradiction
    | succ i => exact ((right_eq ..).mp t).2

def pairs (a : Gaps) (e : Edges) := (range a.length).filter fun i => e (i+1)

theorem Matching.mem (h : Matching a e) : i ∈ pairs a e ↔ e (i+1) = true := by
  simp only [pairs,mem_filter,mem_range]
  exact ⟨And.right,fun t => ⟨by have := legal_bound (h.allowed i t); omega,t⟩⟩

theorem Matching.sep (h : Matching a e) {i j : ℕ} (p : i ∈ pairs a e)
    (q : j ∈ pairs a e) : i+1 ≠ j ∧ j+1 ≠ i := by
  rw [h.mem] at p q
  constructor
  · rintro rfl
    rw [h.separate _ p] at q; contradiction
  rintro rfl
  rw [h.separate _ q] at p; contradiction

theorem left_max (h : Matching a e) : (pairs a e).card ≤ (pairs a (left a)).card := by
  apply card_le_card_of_injOn (fun i => if left a i then i-1 else i)
  · intro i hi
    have l := h.allowed i (h.mem.mp hi)
    apply (left_ok a).mem.mpr
    dsimp only
    split
    next t =>
      have : i ≠ 0 := by rintro rfl; contradiction
      rwa [show i-1+1 = i by omega]
    next t => exact (left_eq ..).mpr ⟨l,by simpa using t⟩
  intro i hi j hj eq
  have := h.sep hi hj
  dsimp only at eq
  split_ifs at eq <;> omega

theorem right_max (h : Matching a e) : (pairs a e).card ≤ (pairs a (right a)).card := by
  apply card_le_card_of_injOn (fun i => if right a (i+2) then i+1 else i)
  · intro i hi
    have l := h.allowed i (h.mem.mp hi)
    apply (right_ok a).mem.mpr
    dsimp only
    split
    next t => exact t
    next t => exact (right_eq ..).mpr ⟨l,by simpa using t⟩
  intro i hi j hj eq
  have := h.sep hi hj
  dsimp only at eq
  split_ifs at eq <;> omega

theorem same (a : Gaps) : (pairs a (left a)).card = (pairs a (right a)).card :=
  le_antisymm (right_max (left_ok a)) (left_max (right_ok a))

end HP3D.Scan
