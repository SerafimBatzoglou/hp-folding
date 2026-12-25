module

public import CubicHP.TrackNarrowRows

/-! The nine rows in order of preference. Each test examines one
distance between successive marks. -/
@[expose] public section
namespace CubicHP.Ratio.Elastic
open Weave

def six (a b u c w d : ℕ) : Clock
  | 0 => 0
  | 1 => a
  | 2 => b
  | 3 => u
  | 4 => c
  | 5 => w
  | _ => d

def narrowPath (a b u c w d : ℕ) : Line :=
  let f := fun r => draw r (six a b u c w d)
  if d = w+3 then f narrow0
  else if c = u+3 then f narrow1
  else if u = b+3 then f narrow2
  else if b = a+2 then f narrow3
  else if w ≠ c+2 then f narrow4
  else if d = w+5 then
    if a = 3 then f narrow5 else f narrow6
  else if a = 3 then f narrow7 else f narrow8

structure Narrow (H : ℕ → Prop) (a b u c w d : ℕ) : Prop where
  zero : H 0
  marks : H a ∧ H b ∧ H u ∧ H c ∧ H w
  spacing : 3 ≤ a ∧ a+2 ≤ b ∧ b+3 ≤ u ∧ u+3 ≤ c ∧ c+2 ≤ w ∧ w+3 ≤ d
  odd : a%2 = 1 ∧ b%2 = 1 ∧ c%2 = 1 ∧ w%2 = 1
  even : u%2 = 0 ∧ d%2 = 0

variable {H : ℕ → Prop} {a b u c w d : ℕ} {gs : List Spec}

theorem Narrow.stamps (s : Narrow H a b u c w d) (l : gs.length = 6)
    (p : Fits (six a b u c w d) 0 gs) : Stamps H d (six a b u c w d) gs := by
  refine ⟨rfl,by rw [l]; rfl,?_,p⟩
  obtain ⟨m,n,r,y,z⟩ := s.marks
  intro i h
  rw [l] at h
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  exacts [s.zero,m,n,r,y,z]

set_option maxHeartbeats 1600000 in
theorem Narrow.paid (s : Narrow H a b u c w d) :
    Template false false false d H 4 (narrowPath a b u c w d) := by
  have := s.spacing
  have := s.odd
  have := s.even
  unfold narrowPath
  dsimp only
  split_ifs
  · apply verified narrow0_ok
    apply s.stamps rfl
    simp [Fits,slack,six]
    omega
  · apply verified narrow1_ok
    apply s.stamps rfl
    simp [Fits,slack,six]
    omega
  · apply verified narrow2_ok
    apply s.stamps rfl
    simp [Fits,slack,six]
    omega
  · apply verified narrow3_ok
    apply s.stamps rfl
    simp [Fits,slack,six]
    omega
  · apply verified narrow4_ok
    apply s.stamps rfl
    simp [Fits,slack,six]
    omega
  · apply verified narrow5_ok
    apply s.stamps rfl
    simp [Fits,slack,six]
    omega
  · apply verified narrow6_ok
    apply s.stamps rfl
    simp [Fits,slack,six]
    omega
  · apply verified narrow7_ok
    apply s.stamps rfl
    simp [Fits,slack,six]
    omega
  · apply verified narrow8_ok
    apply s.stamps rfl
    simp [Fits,slack,six]
    omega

end CubicHP.Ratio.Elastic
