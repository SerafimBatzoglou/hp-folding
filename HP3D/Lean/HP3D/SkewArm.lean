module

public import HP3D.SkewMarch

/-! Reach either fixed exterior rail from a shifted endpoint in any sufficiently long number of physical steps, without obstructing the vertical exit. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


def arm (z p X Y : ℤ) := {v : Cell |
  inside z v ∧ min X Y ≤ col z v ∧ col z v ≤ max X Y ∧ p ≤ v 1 ∧ (col z v=Y → v 1=p)}

variable {z p X Y : ℤ} {n : ℕ}

theorem reach (z p : ℤ) (d : X+2 ≤ Y ∨ Y+2 ≤ X) (e : Pads.lengthX X Y ≤ n) :
    Wire (arm z p X Y) (foot z X p) (foot z Y p) n 7 := by
  let t := if X < Y then X+1 else X-1
  have g : (t=X+1 ∧ t<Y) ∨ (X=t+1 ∧ Y<t) := by unfold t; split <;> omega
  obtain ⟨k,b,v⟩ := march z p t Y
  have u : k < n := by unfold Pads.lengthX at e b; omega
  have w := equal_rails (X:=X) (Y:=t) z p (by omega) (show 0 < n-k by omega)
  have h := w.append v (by
    intro a l r
    apply at_col r.1 _ r.2.2.2
    simp only [rail,Set.mem_union,Set.mem_ofPred_eq,segmentOf] at l r
    omega)
  rw [Nat.sub_add_cancel u.le] at h
  apply h.mono _ le_rfl
  intro a l
  simp only [rail,segmentOf,arm,Set.mem_ofPred_eq,Set.mem_union,inside] at l ⊢
  omega

def sweep (z A D : ℤ) := {v : Cell |
  inside z v ∧ A ≤ col z v ∧ col z v ≤ D ∧ 0 ≤ v 1}

theorem splice {l : List Bool} {w : Gaps} {q A D : ℤ} (h : Row l w p q)
    (left : A+2 ≤ X) (right : X+l.length+1 ≤ D)
    {a b : Gaps} (u : Pads.lengthX X A ≤ Lower.span a)
    (v : Pads.lengthX (X+l.length-1) D ≤ Lower.span b) :
    Lower.Placed (a++w++b)
      ((arm z p X A ∪ region z X l.length p q) ∪ arm z q (X+l.length-1) D)
      (foot z A p) (foot z D q) (7+6*w.length+7) (used l z X) := by
  have d := h.wide
  have t := Returns.Face.flip (reach z p (.inr left) u)
  have r := reach z q (by omega) v
  have f := (endpoints a t).append (h.walk z X) (by
    intro x l w
    apply at_col l.1 <;> simp only [region,arm,Set.mem_ofPred_eq] at l w <;> omega)
  have y := f.append (endpoints b r) (by
    intro x l w
    apply at_col w.1 <;>
      simp only [region,arm,Set.mem_union,Set.mem_ofPred_eq] at l w <;> omega)
  exact y.mono (Set.Subset.refl _) le_rfl (subset_union_right.trans subset_union_left)

end HP3D.Profile.Runs.Skew
