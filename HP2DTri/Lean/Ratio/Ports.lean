module
public import Ratio.Touches
public import Ratio.Halo

/-! Relate positions along the chain to exterior sites of H components. -/
@[expose] public section
namespace Ratio
open Letter Finset

abbrev Ports := Site → Finset Site

structure Assigned (X : Finset Site) (P : Ports) : Prop where
  capacity : ∀ x ∈ X, (P x).card ≤ 2
  sound : ∀ x ∈ X, ∀ y ∈ P x, Adj x y ∧ y ∉ X

namespace Fold
variable {w : Word} (f : Fold w)

def nextTo (_f : Fold w) (i : ℕ) : Finset (Idx w) :=
  univ.filter fun j => w.get j = Letter.P ∧ (i+1 = j.val ∨ j.val+1 = i)

def ports (x : Site) : Finset Site :=
  ((univ.filter fun i => f.pos i = x).biUnion fun i => f.nextTo i.val).image f.pos

theorem ports_eq (i : Idx w) : f.ports (f.pos i) = (f.nextTo i.val).image f.pos := by
  have e : (univ.filter fun j => f.pos j = f.pos i) = {i} := by
    ext j
    simp [f.avoid.eq_iff]
  rw [ports,e,singleton_biUnion]

theorem assigned : Assigned f.black f.ports where
  capacity := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [ports_eq]
    apply card_image_le.trans
    have sub : (f.nextTo i.val).image Fin.val ⊆ {i.val-1,i.val+1} := by
      intro n h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have := (mem_filter.mp hj).2.2
      simp only [mem_insert,mem_singleton]
      omega
    have le := card_le_card sub
    rw [card_image_of_injective _ Fin.val_injective] at le
    have := card_insert_le (i.val-1) ({i.val+1} : Finset ℕ)
    rw [card_singleton] at this
    omega
  sound := by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [ports_eq] at hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨a,b⟩ := (mem_filter.mp hj).2
    refine ⟨?_,by rw [pos_black,mem_hs,a]; decide⟩
    rcases b with e|e
    · exact f.step _ _ e
    · exact (f.step _ _ e).symm

theorem touched_pos {i : ℕ} (hi : i ∈ touched w) :
    i < w.length ∧ f.point i ∈ f.black.biUnion f.ports := by
  have aux (j : Idx w) (hj : w.get j = H) (a : ℕ) (ha : a < w.length) (p : w[a] = P)
      (b : j.val+1 = a ∨ a+1 = j.val) :
      a < w.length ∧ f.point a ∈ f.black.biUnion f.ports := by
    refine ⟨ha,mem_biUnion.mpr ⟨f.pos j,f.pos_black.mpr (mem_hs.mpr hj),?_⟩⟩
    rw [ports_eq,point_eq f ha]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,p,b⟩)
  rcases mem_union.mp hi with e|e
  · obtain ⟨h,g⟩ := mem_steps.mp e
    simp only [ph,decide_eq_true_eq] at g
    exact aux ⟨i+1,h⟩ g.2 i (by omega) g.1 (.inr rfl)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp e
  obtain ⟨h,g⟩ := mem_steps.mp hj
  simp only [hp,decide_eq_true_eq] at g
  exact aux ⟨j,by omega⟩ g.1 (j+1) h g.2 (.inl rfl)

theorem ports_lower : (touched w).card ≤ (f.black.biUnion f.ports).card := by
  apply card_le_card_of_injOn f.point
  · exact fun _ h => (f.touched_pos h).2
  · exact fun _ h _ g e => f.point_inj (f.touched_pos h).1 (f.touched_pos g).1 e

end Fold
end Ratio
