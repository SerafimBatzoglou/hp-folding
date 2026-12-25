module

public import FccHP.Length

/-! At an interior site of a marker the only neighboring interior
sites are its two axial neighbors. This identifies the normal line as
well, independently of the initial chart. -/
@[expose] public section
namespace FccHP.Fold
open Rising
variable {w : Word} {f : Fold w} {N k : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z j : ℤ} {y : Site}

namespace Rising
variable (a : f.Rising x d v p q N k l u)

include a in
theorem axial_only (mz : Deep N z) (h : Marker l u z)
    (mj : -(N : ℤ) < j ∧ j < N) (e : Adj (middle x d v p l z j) y)
    (inner : f.Interior y) :
    y = middle x d v p l z j + v ∨ y = middle x d v p l z j - v := by
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp inner.1
  subst y
  have info := (a.center_point (j := j) mz h (by unfold Small; omega)).1.1
  obtain ⟨t,r,lo,hi,mark,l1,l2,g⟩ := a.toStrip.locate_center mz mj
    (b := l z+1) (by unfold Marker at h; omega) info inner e
  have same : t = z := by
    by_contra ne
    have gap := a.toStrip.nearby_thin a.long mz h (t := t) (by omega) ne
    unfold Marker at mark
    omega
  subst t
  have ne : r ≠ j := fun hr => Adj.ne e (by rw [g,hr]; rfl)
  rcases (show r = j+1 ∨ r = j-1 by omega) with s|s
  · left
    rw [g,s,grid_axial]
    rfl
  · right
    have a1 := grid_axial x d v p z (j-1) (l z+1)
    rw [sub_add_cancel] at a1
    rw [g,s,middle,a1,add_sub_cancel_right]

include a in
theorem axial_interior (mz : Deep N z) (h : Marker l u z)
    (mj : -(N : ℤ) < j ∧ j < N) :
    f.Interior (middle x d v p l z j + v) := by
  rw [middle,← grid_axial]
  exact (a.center_point mz h (j := j+1) (by unfold Small; omega)).1

include a in
theorem compare {N' k' : ℕ} {x' d' v' p' q' : Site} {l' u' : ℤ → ℤ} {z' j' : ℤ}
    (b : f.Rising x' d' v' p' q' N' k' l' u')
    (mz : Deep N z) (h : Marker l u z) (mj : -(N : ℤ) < j ∧ j < N)
    (mz' : Deep N' z') (h' : Marker l' u' z') (mj' : -(N' : ℤ) < j' ∧ j' < N')
    (eq : middle x d v p l z j = middle x' d' v' p' l' z' j') :
    (v' = v ∨ v' = -v) ∧ (d' = d ∨ d' = -d) := by
  have inner := b.axial_interior mz' h' mj'
  rw [← eq] at inner
  have axes := a.axial_only mz h mj (adj_add b.slab.frame.axis _) inner
  rw [sub_eq_add_neg,add_right_inj,add_right_inj] at axes
  refine ⟨axes,?_⟩
  rcases axes with rfl|rfl
  · exact a.slab.frame.parallel b.slab.frame
  · exact a.slab.frame.reverse.parallel b.slab.frame

end Rising
end FccHP.Fold
