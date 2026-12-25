module

public import HP3D.RepairCredit

/-! The vertical, opposite-face and diagonal credits are disjoint
values of a single capacity function. Only a diagonal needs a
case distinction for an earlier refund. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide
namespace Fund

variable {s : Slide} {i j : Ix} (W : Finset Ix)

theorem relocate (c : color i.1 = color j.1) (e : Adj (old i) (old j)) :
    Adj (moved i) (moved j) := by
  change Step _ _ at e ⊢
  simp only [step_delta,tip,later,c,px,py,pz,sub_self,sub_sub_sub_cancel_right] at e ⊢
  exact e

theorem across_faces (c : color i.1 ≠ color j.1) (e : Adj (old i) (old j)) :
    1 ≤ capacity W i j := by
  have u : upper i ≠ old j := fun b => c (congrFun (site_injective b) 1)
  have v : upper j ≠ old i := fun b => c.symm (congrFun (site_injective b) 1)
  simp [capacity,original,e,spent,u,v,relocated]; split <;> norm_num

theorem opposite_bound (d : s.deep i) (w : Way) : 1 ≤ capacity W i (peer w i) := by
  exact across_faces W (by rw [(peer_info d w).1]; omega) (peer_near d w)

theorem straight_bound (d : s.interior i) : 1 + (if i ∈ W ∧ nextZ i ∈ W then (1:ℝ) else 0)
    ≤ capacity W i (nextZ i) := by
  have u : upper i ≠ old (nextZ i) := by
    intro h
    have p : (i.2:ℤ)-side (color i.1) = i.2 := congrFun (site_injective h) 0
    have := side_ne (face i.1); omega
  have v : upper (nextZ i) ≠ old i := by
    intro h
    have p : (i.2:ℤ)-side (color (target i.1)) = i.2 := congrFun (site_injective h) 0
    have := side_ne (face (target i.1)); omega
  simp [capacity,original,spent,u,v,relocated,(straight d).1,(straight d).2]

/-- i is the source and j is the target one column back. If j is
a single-partner repair it spends the old edge, but a moved edge
replaces it when i also has a single partner. -/
theorem diagonal (d : upper j = old i) (b : i ∈ W ∨ j ∉ W) : 1 ≤ capacity W i j := by
  have u : upper i ≠ old j := no_reverse i j d.symm
  have c : color i.1 = color j.1 := congrFun (site_injective d.symm) 1
  have e : Adj (old i) (old j) := adj_symm (d ▸ refund j)
  have g := relocate c e
  rw [capacity,original,ite_eq_left e,spent,ite_eq_right (by simp [u]),spent,relocated]
  by_cases v : j ∈ W
  · simp [v,d,g,b.resolve_right (not_not.mpr v)]
  simp [v]

def diag (i : Ix) : Ix := (target i.1,(earlier i.1 i.2).toNat)

theorem diag_eq (d : s.interior i) : upper (diag i) = old i := by
  obtain ⟨_,e,c,_⟩ := s.target_ok (active_ok d)
  have b := (before_inner d).1.1
  have w : 0 ≤ earlier i.1 i.2 := by omega
  simp only [upper,old,station,later,diag,c,e,targetZ,Int.toNat_of_nonneg w]
  simp [earlier]

theorem diag_bound (d : s.interior i) (b : i ∈ W ∨ diag i ∉ W) :
    1 ≤ capacity W i (diag i) := diagonal W (diag_eq d) b

end Fund
end
end HP3D.Lower.Patch
