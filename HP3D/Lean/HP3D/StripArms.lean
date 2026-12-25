module

public import HP3D.StripSides

/-! Use the unused flanks to reach opposite x extrema below the two strip sides. Each arm needs two straight segments. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

def fringe (x u y z : ℤ) := {v : Cell | v 1=y ∧ min x u ≤ v 0 ∧ v 0 ≤ max x u ∧
  (v=pt x y z ∨ v 2<z)}

open Tiles.Pads
variable {a b w p q : Gaps} {n m k l : ℕ} {A B : Finset Site}

theorem arm (x u y z : ℤ) :
    Wire (fringe x u y z) (pt x y z) (pt u y (z-1)) (1+lengthX x u) 2 := by
  have s : Step (pt x y z) (pt x y (z-1)) := by rw [step_delta]; simp; decide
  have t := Returns.Face.tack (horizontal x u y (z-1)) s (by simp [segmentX]; omega)
  apply t.mono _ le_rfl
  rintro v (rfl|⟨a,b,c,d⟩)
  · simp [fringe]
  exact ⟨c,a,b,.inr (by omega)⟩

def arms (n m : ℕ) (x y : ℤ) := (fringe 0 x 0 (lo n) ∪ region n m) ∪ fringe 2 y 1 (lo m)

theorem left_open (d : 0 < n) (x : ℤ) (v : Cell)
    (u : v ∈ fringe 0 x 0 (lo n)) (t : v ∈ region n m) : v = pt 0 0 (lo n) := by
  obtain ⟨a,_,_,r|r⟩ := u
  · exact r
  simp only [region,crown,side,far,Set.mem_union,Set.mem_ofPred_eq,lo] at t
  unfold lo at r
  rcases t with (h|(rfl|rfl|h))|h <;> first | omega | simp only [py,pz] at *; omega

theorem right_open (d : 0 < m) (x y : ℤ) (v : Cell)
    (u : v ∈ fringe 0 x 0 (lo n) ∪ region n m)
    (t : v ∈ fringe 2 y 1 (lo m)) : v = pt 2 1 (lo m) := by
  obtain ⟨a,_,_,r|r⟩ := t
  · exact r
  simp only [fringe,region,crown,side,far,Set.mem_union,Set.mem_ofPred_eq,lo] at u
  unfold lo at r
  rcases u with h|((h|(rfl|rfl|h))|h) <;> first | omega | simp only [py,pz] at *; omega

theorem extrema {x y : ℤ} (u : x ≤ -65) (v : 67 ≤ y)
    (w : Cell) (h : w ∈ arms n m x y) : x ≤ w 0 ∧ w 0 ≤ y := by
  simp only [arms,fringe,region,side,crown,far,Set.mem_union,Set.mem_ofPred_eq] at h
  rcases h with (h|((h|(rfl|rfl|h))|h))|h <;> first | omega | simp only [px] at *; omega

theorem extend (h : Face a (lo n) n k A) (g : Face b 0 m l B)
    (e : 5 ≤ w.length) (u : 66 ≤ p.length) (v : 66 ≤ q.length) :
    ∃ x y : ℤ, x ≤ -65 ∧ 67 ≤ y ∧
      Lower.Placed (p++(a++w++b)++q) (arms n m x y)
        (pt x 0 (lo n-1)) (pt y 1 (lo m-1)) (2+(k+7+l)+2) (both n m A B) := by
  let x : ℤ := 1-Lower.span p
  let y : ℤ := 1+Lower.span q
  have i := Sweep.span_le p
  have j := Sweep.span_le q
  have r := Returns.Face.flip (arm 0 x 0 (lo n))
  have t := arm 2 y 1 (lo m)
  rw [show 1+lengthX 0 x=Lower.span p by unfold lengthX x; omega] at r
  rw [show 1+lengthX 2 y=Lower.span q by unfold lengthX y; omega] at t
  have f := (endpoints p r).append (assemble h g (e.trans (Sweep.span_le _))) (left_open h.pos x)
  have o := f.append (endpoints q t) (right_open g.pos x y)
  exact ⟨x,y,by unfold x; omega,by unfold y; omega,
    o.mono (Set.Subset.refl _) le_rfl (subset_union_right.trans subset_union_left)⟩

end

end HP3D.Profile.Runs.Strip
