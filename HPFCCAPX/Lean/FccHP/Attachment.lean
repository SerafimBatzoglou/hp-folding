module

public import FccHP.Orientation

/-! A black tip is attached to an H center. The two sites need not
have the same normal or axial coordinate. -/
@[expose] public section
namespace FccHP

variable {w : Word} {i : Idx w} {k N : ℕ}

def Attached (i : Idx w) := i ∈ hs w → Tip i → ∃ j : Idx w, Center j ∧ Along i j

open scoped Classical in
noncomputable def faceSeeds (w : Word) (k : ℕ) :=
  rowSeeds w k ∪ Finset.univ.filter (fun i : Idx w => ¬ Attached i)

theorem row_subset_face (w : Word) (k : ℕ) : rowSeeds w k ⊆ faceSeeds w k :=
  Finset.subset_union_left

open scoped Classical in
theorem attached_of_out (h : i ∉ faceSeeds w k) : Attached i :=
  Classical.byContradiction (fun n => h (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩)))

namespace Fold
variable {f : Fold w} {x d v p q : Site} {l u : ℤ → ℤ} {z b : ℤ}

def AttachedBox (f : Fold w) (x : Site) (N : ℕ) :=
  ∀ i, f.pos i ∈ box (3*N+4) x → Attached i

structure Oriented (f : Fold w) (x d v p q : Site) (N k : ℕ) (l u : ℤ → ℤ) : Prop
    extends f.Strip x d v p q N k l u where
  long : 400 ≤ k
  tied : f.AttachedBox x N

namespace Strip
variable (a : f.Strip x d v p q N k l u)

include a in
theorem locate_center {j : ℤ} (m : Deep N z) (mj : -(N : ℤ) < j ∧ j < N) (bounds : l z ≤ b ∧ b ≤ u z)
    (black : grid x d v p z j b ∈ f.black) (h : f.Interior (f.pos i))
    (e : Adj (grid x d v p z j b) (f.pos i)) :
    ∃ t r, z-1 ≤ t ∧ t ≤ z+1 ∧ Marker l u t ∧
      2*j+z-2 ≤ 2*r+t ∧ 2*r+t ≤ 2*j+z+2 ∧ f.pos i = grid x d v p t r (l t+1) := by
  unfold Deep at m
  obtain ⟨t,s,r,eq,zt,tz,lj,hj,lo,hi⟩ := a.slab.frame.grid_neighbor
    (lattice_black black) (f.lattice i) e
  have mt : InRows N t := by unfold InRows; omega
  have col := a.slab.columns t s (by unfold Small; omega) (by unfold Small; omega)
  have gap : l t-1 ≤ r ∧ r ≤ u t+1 := by
    rcases (show t = z ∨ t = z+1 ∨ t = z-1 by omega) with w'|w'|w'
    · subst t; omega
    · have s := a.slab.low z
      have t' := a.slab.high z
      subst t; omega
    · have s := a.slab.low (z-1)
      have t' := a.slab.high (z-1)
      rw [sub_add_cancel] at s t'
      subst t; omega
  have axial := dot_box (adj_box e) a.slab.frame.axis
  have left := (a.slab.frame.grid_proj x z j b).2.1
  have right := (a.slab.frame.grid_proj x t s r).2.1
  rw [dot_sub] at left right
  rw [eq] at axial h
  refine ⟨t,s,zt,tz,?_⟩
  by_cases mid : l t < r ∧ r < u t
  · have mark := (a.thickness mt).resolve_left (by omega)
    refine ⟨mark,by omega,by omega,?_⟩
    unfold Marker at mark
    rwa [show l t+1 = r by omega]
  rcases (show r = l t-1 ∨ r = l t ∨ r = u t ∨ r = u t+1 by omega) with r'|r'|r'|r'
  · rw [r',grid_back,sub_eq_add_neg] at h
    exact (col.low.2 h.1).elim
  · rw [r'] at h
    exact (h.no_exit (dir_neg a.slab.frame.normal) col.low).elim
  · rw [r'] at h
    exact (h.no_exit a.slab.frame.normal col.high).elim
  · rw [r',grid_normal] at h
    exact (col.high.2 h.1).elim

include a in
theorem adjacent_marker (m : Deep N z) (bounds : l z ≤ b ∧ b ≤ u z)
    (black : grid x d v p z 0 b ∈ f.black) (h : f.Interior (f.pos i))
    (e : Adj (grid x d v p z 0 b) (f.pos i)) :
    ∃ t, z-1 ≤ t ∧ t ≤ z+1 ∧ Marker l u t := by
  obtain ⟨t,_,l',r',mark,_⟩ := a.locate_center m (by unfold Deep at m; omega) bounds black h e
  exact ⟨t,l',r',mark⟩

end Strip
namespace Oriented
variable (a : f.Oriented x d v p q N k l u)

include a in
theorem tip_marker (m : Deep N z) (bounds : l z ≤ b ∧ b ≤ u z)
    (black : grid x d v p z 0 b ∈ f.black) {y : Site}
    (tip : f.marks (grid x d v p z 0 b) = {y}) :
    ∃ t, z-1 ≤ t ∧ t ≤ z+1 ∧ Marker l u t := by
  obtain ⟨j,eq,h⟩ := single_tip tip
  have c : f.pos j ∈ box (3*N+2) x := by
    have sz : Small N z := by unfold Deep at m; unfold Small; omega
    have low := a.slab.low.control (by have := a.slab.low0; unfold Small; omega) sz
    have high := a.slab.high.control (by rw [a.slab.high0]; unfold Small; decide) sz
    rw [eq]
    exact a.slab.frame.grid_box x sz (by unfold Small; omega) (by unfold Small at *; omega)
  obtain ⟨t,g,e⟩ := a.tied _ (box_mono c (by omega)) (f.black_pos.mp (by rw [eq]; exact black)) h
  have edge := f.adj_of_along e
  have point := a.slab.clean _ (box_mono (box_add c (adj_box edge)) (by omega))
  rw [eq] at edge
  exact a.toStrip.adjacent_marker m bounds black (interior_of_center g point) edge

theorem valley_near (m : Deep N z) (h : a.slab.top.Valley z ∨ a.slab.bottom.Valley z) :
    ∃ t, z-1 ≤ t ∧ t ≤ z+1 ∧ Marker l u t := by
  have r : -(N : ℤ) < z ∧ z < N := by unfold Deep at m; omega
  have j : -(N : ℤ) < 0 ∧ 0 < (N : ℤ) := by omega
  have col := a.slab.columns z 0 (by unfold Small; omega) (by unfold Small; omega)
  have gap := col.width
  rcases h with t|t
  · have s := a.slab.top.valley_mark r j t
    rw [Slab.top_base] at s
    exact a.tip_marker m (by omega) col.high.1 s
  · have s := a.slab.bottom.valley_mark r j t
    rw [Slab.bottom_base] at s
    exact a.tip_marker m (by omega) col.low.1 s

end Oriented
end Fold
end FccHP
