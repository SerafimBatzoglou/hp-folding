module

public import FccHP.TipCount

/-! Any failed middle in the segment has a bad incident H tip. Choose
one per failure. Distinct middles cannot charge the same tip. -/
@[expose] public section
namespace FccHP.Fold
open Rising
variable {w : Word} {f : Fold w} {N k M : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {y z t L U : ℤ} {i : Idx w}

namespace Bounded
variable (a : f.Bounded x d v p q N k M l u)

def Correct (y z t : ℤ) (i : Idx w) :=
  ∀ j ∈ bonded i, a.Lower y z j ∨ a.Upper z t j

include a in
theorem regular_center (m : Deep N z) (mark : Marker l u z)
    (pad : -(N : ℤ) ≤ L ∧ U ≤ N) (h : i ∈ centers f x d v p l z L U) :
    Center i ∧ Regular k i := by
  obtain ⟨j,mj,e⟩ := centers_mem.mp h
  rw [Finset.mem_Icc] at mj
  have g := a.toRising.center_point (j := j) m mark (by unfold Small; omega)
  rw [← e] at g
  exact ⟨g.1.center,a.good i g.2⟩

theorem center_count (c : Corridor N M l u y z L U) (e : Corridor N M l u z t L U)
    (many : 5 ≤ (Finset.Icc L U).card) :
    ∃ F : Finset (Idx w), F.card ≤ tipCost M ∧
      ∀ i ∈ centers f x d v p l z L U, i ∉ F → a.Correct y z t i := by
  classical
  obtain ⟨E,cost,g⟩ := a.tip_count c e many
  let I := centers f x d v p l z L U
  let F := I.filter fun i => ∃ j ∈ bonded i, f.pos j ∈ E
  have reg (i) (m : i ∈ I) : Center i ∧ Regular k i :=
    a.regular_center (c.deep ⟨c.markers.lt.le,le_rfl⟩) c.markers.right (by have := c.cols; omega) m
  have need (i) (h : i ∈ F) : ∃ j ∈ bonded i, f.pos j ∈ E := (Finset.mem_filter.mp h).2
  let tip := fun i => if h : i ∈ F then Classical.choose (need i h) else i
  have spec (i) (m : i ∈ F) : tip i ∈ bonded i ∧ f.pos (tip i) ∈ E := by
    simp only [tip,dite_eq_left m]
    exact Classical.choose_spec (need i m)
  refine ⟨F,?_,?_⟩
  · apply le_trans _ cost
    apply Finset.card_le_card_of_injOn (fun i => f.pos (tip i)) (fun i h => (spec _ h).2)
    intro i hi j hj eq
    have r := reg i (Finset.mem_filter.mp hi).1
    have s := reg j (Finset.mem_filter.mp hj).1
    have same : tip i = tip j := f.unique eq
    have m := (spec _ hi).1
    exact bonded_unique r.1 s.1 m (by rw [same]; exact (spec _ hj).1) ((r.2.arms r.1).2 _ m).one
  · intro i m safe j b
    apply g j (Finset.mem_image.mpr ⟨j,Finset.mem_biUnion.mpr ⟨i,m,b⟩,rfl⟩)
    exact fun h => safe (Finset.mem_filter.mpr ⟨m,j,b,h⟩)

end Bounded
end FccHP.Fold
