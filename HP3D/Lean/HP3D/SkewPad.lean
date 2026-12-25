module

public import HP3D.SkewArm

/-! Pin the two tips to either diagonal on their respective rails. Exactly the tip start is shared by the extension and its vertical pad. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Tiles.Pads

def tip (z X p : ℤ) (h : 0 ≤ p ∧ p ≤ 1) : Tip :=
  ⟨(X+1)/2,p,z-X/2,(X+1)/2,h.1,by omega⟩

theorem tip_space {z X p : ℤ} {h : 0 ≤ p ∧ p ≤ 1} :
    (tip z X p h).space=rail z X p := by
  rw [rail_eq]
  ext v
  simp [Tip.space,tip,segmentX,Returns.Face.top]
  omega

theorem tip_cost {z X p : ℤ} {h : 0 ≤ p ∧ p ≤ 1} :
    (tip z X p h).cost ≤ 2 := by
  simp [Tip.cost,tip,lengthX]
  omega

variable {z X A D p q : ℤ} {w a b : Gaps} {l : List Bool}

def room (w : ℕ) (z : ℤ) : Set Cell :=
  {v | inside z v ∧ -1 ≤ v 0 ∧ v 0 ≤ w ∧ 0 ≤ v 1}

theorem Row.extend (h : Row l w p q) (z : ℤ)
    (left : A+2 ≤ X) (right : X+l.length+1 ≤ D)
    (u : lengthX X A ≤ Lower.span a)
    (v : lengthX (X+l.length-1) D ≤ Lower.span b)
    {m : ℕ} (a' : -3 ≤ A) (b' : D ≤ 2*(m:ℤ)) {S : Finset Site} :
    Chain (a++w++b) (room m z) (tip z A p ⟨h.ends.1,h.ends.2.1⟩)
      (tip z D q h.ends.2.2) (7+6*w.length+7) (used l z X) S 0 := by
  have d := h.wide
  have t := h.ends
  refine ⟨?_,?_,?_,_,?_,keep (splice h left right u v) _,?_,?_⟩
  · rw [tip_space]; intro x y; simp only [rail,room,col,inside,Set.mem_ofPred_eq] at y ⊢; omega
  · rw [tip_space]; intro x y; simp only [rail,room,col,inside,Set.mem_ofPred_eq] at y ⊢; omega
  · rw [tip_space,tip_space]
    exact Set.disjoint_left.mpr fun x g e => by have := g.2.1; have := e.2.1; omega
  · intro x y
    simp only [room,region,arm,inside,col,Set.mem_union,Set.mem_ofPred_eq] at y ⊢
    omega
  · intro x g e
    rw [tip_space] at e
    change x = foot z A p
    apply at_col e.1 e.2.1
    simp only [rail,region,arm,Set.mem_union,Set.mem_ofPred_eq] at g e
    omega
  intro x g e
  rw [tip_space] at e
  change x = foot z D q
  apply at_col e.1 e.2.1
  simp only [rail,region,arm,Set.mem_union,Set.mem_ofPred_eq] at g e
  omega

end HP3D.Profile.Runs.Skew
