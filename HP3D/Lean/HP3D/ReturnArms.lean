module

public import HP3D.ReturnContour

/-! Approach a selected H from either endpoint. A backward return needs the climb to level two, a forward return the climb to three. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Face
open Grid Lower FccHP

def rise (forward : Bool) : ℤ := if forward then 3 else 2
def sign (forward : Bool) : ℤ := if forward then 1 else -1

def head (x : ℤ) (f : Bool) := pt x 3 (sign f)
def flank (x p : ℤ) (f : Bool) := top x p 0 ∪ top x 3 (sign f)

theorem backward_rails (x : ℤ) :
    Both (pt x 2 0) (pt x 3 (-1)) (flank x 2 false) := by
  have d : Step (pt x 2 0 + pt 0 1 0) (pt x 3 (-1)) := by
    simp [step_delta]; decide
  have e : Step (pt x 2 0) (pt x 3 (-1)) := by simp [step_delta]; decide
  apply (parallel e vertical_dir (.inl d) 2 (by simp) rfl).mono
  rintro w (rfl|rfl|⟨m,rfl⟩|⟨m,rfl⟩)
  · exact .inl ⟨rfl,le_rfl,rfl⟩
  · exact .inr ⟨rfl,le_rfl,rfl⟩
  · left; simp [ray,top]; omega
  right; simp [ray,top,sign]; omega

theorem rails (x : ℤ) (f : Bool) :
    Both (pt x (rise f) 0) (head x f) (flank x (rise f) f) := by
  cases f
  · exact backward_rails x
  exact along_rails x 3 0

theorem arm_rec (x : ℤ) (f : Bool) (k n : ℕ) (h : 0 < n) :
    Wire (flank x (rise f-k) f) (pt x (rise f-k) 0) (head x f) (k+n) (k+5) := by
  induction k with
  | zero => simpa using wiring (rails x f).1 h
  | succ k ih =>
    let y := rise f-(k+1:ℕ)
    have e : rise f-k = y+1 := by unfold y; omega
    rw [e] at ih
    have v := tack ih (vertical x y 0) (by cases f <;> simp [flank,top,sign])
    rw [show k+1+n=1+(k+n) by omega]
    apply v.mono _ (by omega)
    rintro w (rfl|l|r)
    · exact .inl ⟨rfl,le_rfl,rfl⟩
    · exact .inl ⟨l.1,(show y ≤ y+1 by omega).trans l.2.1,l.2.2⟩
    exact .inr r

theorem arm (x p : ℤ) (f : Bool) (e : 0 ≤ p ∧ p ≤ 2) (n : ℕ)
    (h : rise f - p < n) :
    Wire (flank x p f) (pt x p 0) (head x f) n 8 := by
  have y : 2 ≤ rise f ∧ rise f ≤ 3 := by cases f <;> decide
  let k := (rise f - p).toNat
  have v := arm_rec x f k (n-k) (by unfold k; omega)
  rw [show rise f-k = p by unfold k; omega,show k+(n-k)=n by unfold k; omega] at v
  exact v.mono (Set.Subset.refl _) (by unfold k; omega)

end Face

end HP3D.Profile.Runs.Returns
