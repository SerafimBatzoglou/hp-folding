module

public import HP3D.StripCrown

/-! Assemble two side walks and the top connector. Both sides use the same entry and exit abscissa in their own coordinates. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
def side (z : ℤ) (n : ℕ) := {v : Cell |
  -65 ≤ v 0 ∧ v 0 ≤ 65 ∧ v 1 ≤ 0 ∧ z ≤ v 2 ∧ v 2 < z+n}

def far (m : ℕ) := {v : Cell |
  -63 ≤ v 0 ∧ v 0 ≤ 67 ∧ 1 ≤ v 1 ∧ lo m ≤ v 2 ∧ v 2 ≤ 0}

structure Face (a : Gaps) (z : ℤ) (n k : ℕ) (A : Finset Site) : Prop where
  pos : 0 < n
  extra : Extra z n A
  path : Lower.Placed a (side z n) (pt 0 0 z) (pt 0 0 (z+n-1)) k (retained z n A)

variable {a b w : Gaps} {n m k l : ℕ} {A B : Finset Site}

theorem Face.invert (g : Face b 0 m l B) :
    Lower.Placed b (far m) (pt 2 1 0) (pt 2 1 (lo m)) l (mirror.carry (retained 0 m B)) := by
  have q := transform (t:=far m) g.path mirror (by
    intro v hv
    simp only [side,Set.mem_ofPred_eq] at hv
    simp [far,lo,Frame.pos,mirror]; omega)
  rw [show mirror.pos (pt 0 0 0) = pt 2 1 0 by
        apply extCell <;> simp [mirror,Frame.pos],
      show mirror.pos (pt 0 0 (0+(m:ℤ)-1)) = pt 2 1 (lo m) by
        apply extCell <;> simp [mirror,Frame.pos,lo]] at q
  exact q

def region (n m : ℕ) := (side (lo n) n ∪ crown) ∪ far m

theorem assemble (h : Face a (lo n) n k A) (g : Face b 0 m l B) (e : 5 ≤ Lower.span w) :
    Lower.Placed (a++w++b) (region n m) (pt 0 0 (lo n)) (pt 2 1 (lo m))
      (k+7+l) (both n m A B) := by
  have v := h.path
  rw [show lo n+n-1 = 0 by unfold lo; omega] at v
  have j := v.append (endpoints w (arch e)) (by
    intro u x y
    simp only [side,Set.mem_ofPred_eq,lo] at x
    rcases y with rfl|rfl|y
    · rfl
    · simp at x
    omega)
  have p := j.append g.invert (by
    intro u x y
    simp only [far,Set.mem_ofPred_eq] at y
    rcases x with x|x
    · simp only [side,Set.mem_ofPred_eq] at x
      omega
    rcases x with rfl|rfl|x
    · simp at y
    · rfl
    omega)
  exact p.mono (Set.Subset.refl _) le_rfl (union_subset_union subset_union_left (Subset.refl _))
end

end HP3D.Profile.Runs.Strip
