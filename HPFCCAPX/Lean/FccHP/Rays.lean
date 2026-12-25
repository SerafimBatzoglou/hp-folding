module

public import FccHP.Ray

/-! Read both rays from the normalized height profile. Up to and
including the next marker the outer black sites have constant height
in the affine grid. -/
@[expose] public section
namespace FccHP.Fold.Rising

variable {w : Word} {f : Fold w} {x d v p q : Site} {l u : ℤ → ℤ}
  {N k : ℕ} {z t j r : ℤ} (a : f.Rising x d v p q N k l u)

include a in
theorem upper_flat (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t)
    (lo : z < r) (hi : r ≤ t) : u r = l z+1 := by
  have flat := (a.strip_heights mz mt h).1
  have u1 := (a.pattern mz).1
  rw [flag,ite_eq_left h.left] at u1
  have m := h.left
  unfold Marker at m
  have := flat (z+1) (by omega) (by omega)
  have := flat r lo hi
  omega

include a in
theorem lower_flat (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t)
    (lo : z ≤ r) (hi : r < t) : l r = l t+1 := by
  have flat := (a.strip_heights mz mt h).2
  have low := (a.pattern (z := t-1) (by unfold Deep at *; omega)).2
  rw [sub_add_cancel,flag,ite_eq_left h.right] at low
  have := flat (t-1) (by omega) (by omega)
  have := flat r lo hi
  omega

theorem upper_point (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t)
    (lo : 1 ≤ r) (hi : r ≤ t-z) (j b : ℤ) :
    a.slab.top.base (z+r) (j+b) = middle x d v p l z j + r • p + b • v := by
  rw [Slab.top_base,a.upper_flat mz mt h (by omega) (by omega),middle,grid,grid,add_zsmul,add_zsmul]
  abel

theorem lower_point (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t)
    (lo : 1 ≤ r) (hi : r ≤ t-z) (j b : ℤ) :
    a.slab.bottom.base (t-r) (j-b) = middle x d v p l t j + r • (-p) + b • (-v) := by
  rw [Slab.bottom_base,a.lower_flat mz mt h (by omega) (by omega),middle,grid,grid,
    sub_zsmul,sub_zsmul,zsmul_neg,zsmul_neg]
  abel

include a in
theorem upper_ray (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t)
    (pad : -(N : ℤ)+(t-z) ≤ j ∧ j ≤ (N : ℤ)-(t-z)) :
    f.Ray (middle x d v p l z j) d v p (t-z) := by
  refine ⟨by have := a.apart mz mt h; omega,?_⟩
  intro r lo hi b lb ub
  have sz : Small N (z+r) := by unfold Deep at mz mt; unfold Small; omega
  have sj : Small N (j+b) := by unfold Small; omega
  have mid : InRows N (z+r) := by unfold Deep at mz mt; unfold InRows; omega
  have line := a.slab.columns _ _ sz sj
  rw [← a.upper_point mz mt h lo hi,Slab.top_base,← grid_back]
  refine ⟨line.high,?_⟩
  by_cases endRow : r = t-z
  · have mark := h.right
    rw [← show z+r = t by omega] at mark
    unfold Marker at mark
    exact ⟨iff_of_true (line.inner _ (by omega) (by omega)) endRow,fun e => by omega⟩
  have thin := (a.toStrip.thickness mid).resolve_right (h.gap (z+r) (by omega) (by omega))
  rw [show u (z+r)-1 = l (z+r) by omega]
  exact ⟨iff_of_false (fun g => g.no_exit (dir_neg a.slab.frame.normal) line.low) endRow,fun _ => line.low.2⟩

include a in
theorem lower_ray (mz : Deep N z) (mt : Deep N t) (h : Successive l u z t)
    (pad : -(N : ℤ)+(t-z) ≤ j ∧ j ≤ (N : ℤ)-(t-z)) :
    f.Ray (middle x d v p l t j) (-d) (-v) (-p) (t-z) := by
  refine ⟨by have := a.apart mz mt h; omega,?_⟩
  intro r lo hi b lb ub
  have sz : Small N (t-r) := by unfold Deep at mz mt; unfold Small; omega
  have sj : Small N (j-b) := by unfold Small; omega
  have mid : InRows N (t-r) := by unfold Deep at mz mt; unfold InRows; omega
  have line := a.slab.columns _ _ sz sj
  rw [← a.lower_point mz mt h lo hi,Slab.bottom_base,sub_neg_eq_add,← grid_normal,sub_neg_eq_add]
  refine ⟨line.low,?_⟩
  by_cases endRow : r = t-z
  · have mark := h.left
    rw [← show t-r = z by omega] at mark
    unfold Marker at mark
    exact ⟨iff_of_true (line.inner _ (by omega) (by omega)) endRow,fun e => by omega⟩
  have thin := (a.toStrip.thickness mid).resolve_right (h.gap (t-r) (by omega) (by omega))
  rw [← thin]
  exact ⟨iff_of_false (fun g => g.no_exit a.slab.frame.normal line.high) endRow,fun _ => line.high.2⟩

end FccHP.Fold.Rising
