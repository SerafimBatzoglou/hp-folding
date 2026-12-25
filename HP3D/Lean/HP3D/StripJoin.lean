module

public import HP3D.StripWiden

/-! Prove the entire table of interlevel bridge positions, including the exceptional last site for an increasing join with two interior beads. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Bend

def tip (x : ℤ) := if x=0 then -1 else x+1

def solo (x y z : ℤ) :=
  if x=0 ∨ y<x then pt (tip y) 0 (z+1) else pt (tip x) 0 z

def firstAt (x y z : ℤ) (n : ℕ) :=
  if n=0 then solo x y z else pt (tip x) 0 z

def lastAt (x y z : ℤ) (n : ℕ) :=
  if n=0 then solo x y z else pt (tip y) 0 (if n=1 ∧ x<y then z else z+1)

variable {x y : ℤ}

theorem equal (h : x=0 ∨ 2 ≤ x ∧ x ≤ 3) (z : ℤ) (n : ℕ) :
    Span (room x x z) (pt x 0 z) (pt x 0 (z+1))
      (firstAt x x z n) (lastAt x x z n) n 132 := by
  rw [← same]
  have i : Next x (endX x) (tip x) := by unfold Next endX tip; split <;> omega
  cases n with
  | zero =>
    have t : solo x x z = pt (tip x) 0 (if x < tip x then z else z+1) := by
      by_cases e : x=0
      · simp [solo,tip,e]
      simp [solo,tip,e]
    simp only [firstAt,lastAt,ite_true,t]
    exact pair i
  | succ n =>
    have e : tip x-(64:ℤ) ≤ endX x ∧ endX x ≤ tip x+64 := by
      unfold endX tip; split <;> omega
    have v := reach (tip x) (endX x) z (k:=64) (by simpa using e) (n:=n+1) (by omega)
    simpa [firstAt,lastAt] using (peel i v).mono (Set.Subset.refl _) (show 2*64+3 ≤ 132 by decide)

theorem spans (h : allowed x y) (z : ℤ) (n : ℕ) :
    Span (room x y z) (pt x 0 z) (pt y 0 (z+1))
      (firstAt x y z n) (lastAt x y z n) n 132 := by
  by_cases e : x=y
  · subst y
    exact equal (by unfold allowed at h; omega) z n
  rcases show (x=2 ∧ y=3) ∨ (x=3 ∧ y=2) by unfold allowed at h; omega with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · cases n with
    | zero => exact upOne z
    | succ n => simpa [firstAt,lastAt,tip] using up z n
  cases n with
  | zero => exact downOne z
  | succ n => simpa [firstAt,lastAt,tip] using down z n

theorem wire (h : allowed x y) (z : ℤ) {n : ℕ} (a : 0 < n) (b : x<y → 2 ≤ n) :
    Wire (room x y z) (pt x 0 z) (pt y 0 (z+1)) n 134 := by
  match n with
  | 0 => omega
  | 1 =>
    have d : Step (pt x 0 z) (pt y 0 (z+1)) := by
      rcases show y=x ∨ (x=3 ∧ y=2) by unfold allowed at h; omega with rfl|⟨rfl,rfl⟩
      · exact axis ..
      rw [step_delta]; simp; decide
    exact (Wire.edge d (diff _ _ _)).mono (Set.insert_subset (lower ..)
      (Set.singleton_subset_iff.mpr (upper ..))) (by decide)
  | n+2 => exact (spans h z n).wire

end Bend

end HP3D.Profile.Runs.Strip
