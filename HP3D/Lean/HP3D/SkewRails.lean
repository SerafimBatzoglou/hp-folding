module

public import HP3D.SkewRibbon

/-! The two rails above neighboring zigzag columns can carry any length at least two even when the endpoints have unequal heights. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Returns

def inside (z : ℤ) (v : Cell) := z ≤ v 0+v 2 ∧ v 0+v 2 ≤ z+1
def col (z : ℤ) (v : Cell) := v 0-v 2+z
def rail (z X p : ℤ) : Set Cell := {v | inside z v ∧ col z v=X ∧ p ≤ v 1}

variable {X Y z p q : ℤ}

@[simp] theorem index (z X p : ℤ) : col z (foot z X p)=X := by
  simp [col,foot]; omega

@[simp] theorem inside_foot (z X p : ℤ) : inside z (foot z X p) := by
  unfold inside; rw [sum_at]; omega

theorem at_col {v : Cell} (h : inside z v) (a : col z v=X) (b : v 1=p) :
    v=foot z X p := by
  apply extCell <;> simp [foot,inside,col] at * <;> omega

theorem rail_eq (z X p : ℤ) : rail z X p=Face.top ((X+1)/2) p (z-X/2) := by
  ext v
  simp [rail,Face.top,inside,col]; omega

theorem rails (z X p : ℤ) :
    Both (foot z X p) (foot z (X+1) p) (rail z X p ∪ rail z (X+1) p) := by
  rw [rail_eq,rail_eq,foot,foot]
  by_cases e : X%2=0
  · rw [show (X+1+1)/2=(X+1)/2+1 by omega,show (X+1)/2=X/2 by omega]
    exact Face.across_rails ..
  rw [show (X+1+1)/2=(X+1)/2 by omega,Set.union_comm]
  have t := Face.along_rails ((X+1)/2) p (z-(X+1)/2)
  rw [show z-(X+1)/2+1=z-X/2 by omega] at t
  exact ⟨t.2,t.1⟩

theorem equal_rails (z p : ℤ) (d : Y=X+1 ∨ X=Y+1) {n : ℕ} (h : 0 < n) :
    Wire (rail z X p ∪ rail z Y p) (foot z X p) (foot z Y p) n 5 := by
  rcases d with rfl|rfl
  · exact Face.wiring (rails ..).1 h
  rw [Set.union_comm]
  exact Face.wiring (rails ..).2 h

theorem rise (z p : ℤ) (d : Y=X+1 ∨ X=Y+1) {n : ℕ} (h : 2 ≤ n) :
    Wire (rail z X p ∪ rail z Y (p+1)) (foot z X p) (foot z Y (p+1)) n 6 := by
  have t := Face.tack (equal_rails z (p+1) d (n:=n-1) (by omega))
    (show Step (foot z X p) (foot z X (p+1)) from Face.vertical ..)
    (by simp [rail,foot,inside,col])
  rw [show 1+(n-1)=n by omega] at t
  apply t.mono _ le_rfl
  rintro v (rfl|l|r)
  · left; simp [rail,show foot z X p 1=p from rfl]
  · exact .inl ⟨l.1,l.2.1,by have := l.2.2; omega⟩
  exact .inr r

theorem wire (z X : ℤ) {n : ℕ} (h : 2 ≤ n) (d : p-1 ≤ q ∧ q ≤ p+1) :
    Wire (rail z X p ∪ rail z (X+1) q) (foot z X p) (foot z (X+1) q) n 6 := by
  rcases show q=p ∨ q=p+1 ∨ p=q+1 by omega with rfl|rfl|rfl
  · exact (equal_rails (X:=X) z q (.inl rfl) (by omega : 0<n)).mono (Set.Subset.refl _) (by decide)
  · exact rise z p (.inl rfl) h
  rw [Set.union_comm]
  exact Face.flip (rise z q (.inr rfl) h)

end HP3D.Profile.Runs.Skew
