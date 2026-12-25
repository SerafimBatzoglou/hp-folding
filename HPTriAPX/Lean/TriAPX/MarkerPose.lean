module
public import TriAPX.MarkerGroup

/-! Rotate a list through a half-turn when moving west. This swaps
upper and lower rows, and places both visits by the same translation. -/
@[expose] public section
namespace TriAPX.Patch
open Strip

def heading (f top : Bool) := if f then top else !top
def panel (f : Bool) (x : ℤ) (z : Site) := if f then z+(x-10,-1) else (x+10,0)-z
def originAt (f : Bool) (x j : ℤ) : Site := (if f then x+1 else x-(2*j+4)+1,-1)

theorem panelOne (f : Bool) (x : ℤ) : Function.Injective (panel f x) := by
  intro p q e
  cases f <;> simp [panel] at e <;> exact e

theorem panelEdge (f : Bool) (x : ℤ) (p q : Site) (h : Adj p q) :
    Adj (panel f x p) (panel f x q) := by
  cases f
  · simp only [panel,Bool.false_eq_true,ite_false,Adj,sub_sub_sub_cancel_left]
    exact h.symm
  simp only [panel,ite_true,Adj,add_sub_add_right_eq_sub]
  exact h

theorem panelAt (f top : Bool) (x y j t : ℤ) :
    panel f x (walk j (heading f top) (heading f top) t +
      (10+orderX f y-orderX f x+1,0)) =
    walk j top (heading f top) t + originAt f y j := by
  cases f <;> cases top <;>
    simp [panel,walk,turn,heading,orderX,originAt,Prod.ext_iff] <;> omega

def wallY (top : Bool) : ℤ := if top then 0 else -1

theorem panelEnds (f top : Bool) (x d : ℤ) :
    panel f x (0,Line.height (heading f top)) =
      (orderX f (orderX f x-10),wallY top) ∧
    panel f x (10+d+10,Line.height (heading f top)) =
      (orderX f (orderX f x+d+10),wallY top) := by
  cases f <;> cases top <;>
    simp [panel,heading,orderX,wallY,Line.height] <;> omega

theorem panelBox (f top : Bool) (x d : ℤ) {z : Site}
    (a : 0 ≤ z.1) (c : z.1 ≤ 10+d+10) (b : Line.band (heading f top) z.2)
    (p : z.2 ≠ Line.height (heading f top) → 10 ≤ z.1 ∧ z.1 ≤ 10+d) :
    orderX f x-10 ≤ orderX f (panel f x z).1 ∧
    orderX f (panel f x z).1 ≤ orderX f x+d+10 ∧
    (if top then 0 ≤ (panel f x z).2 ∧ (panel f x z).2 ≤ 1
     else -2 ≤ (panel f x z).2 ∧ (panel f x z).2 ≤ -1) ∧
    ((panel f x z).2 ≠ wallY top →
      orderX f x ≤ orderX f (panel f x z).1 ∧ orderX f (panel f x z).1 ≤ orderX f x+d) := by
  cases f <;> cases top <;>
    simp [panel,heading,orderX,wallY,Line.height,Line.band] at b p ⊢ <;> omega

end TriAPX.Patch
