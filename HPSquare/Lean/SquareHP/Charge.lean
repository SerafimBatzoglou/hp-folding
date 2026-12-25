module

public import SquareHP.Bracket

/-! Charge each non-extreme bend to a distinct extra rank on the common
    first or last interior A arm. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open scoped Classical

theorem except_extremes {ι : Type} (U V : Finset ι) (k : ι → ℕ) (inj : Function.Injective k)
    (h : ∀ i ∈ U, ∀ j l, k j < k i → k i < k l → i ∈ V) : U.card ≤ V.card + 2 := by
  let low := U.filter fun i => ∀ j, k i ≤ k j
  let high := U.filter fun i => ∀ j, k j ≤ k i
  have a : low.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact inj (le_antisymm ((Finset.mem_filter.mp hi).2 j) ((Finset.mem_filter.mp hj).2 i))
  have b : high.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact inj (le_antisymm ((Finset.mem_filter.mp hj).2 i) ((Finset.mem_filter.mp hi).2 j))
  have sub : U ⊆ V ∪ (low ∪ high) := by
    intro i hi
    by_cases left : ∀ j, k i ≤ k j
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,left⟩))
    by_cases right : ∀ j, k j ≤ k i
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,right⟩))
    push Not at left right
    obtain ⟨j,hj⟩ := left
    obtain ⟨l,hl⟩ := right
    exact Finset.mem_union_left _ (h i hi j l hj hl)
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have := Finset.card_union_le low high
  omega

variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)

abbrev Entry := ↥(B.spanning f)

noncomputable def pick (i : B.Entry f) : B.Spine f i.val :=
  Classical.choice (B.spine_exists f i.property)

noncomputable def bends (e : Bool) : Finset (B.Entry f) :=
  Finset.univ.filter fun i => (B.pick f i).Bent e

noncomputable def charged (e : Bool) : Finset (B.Entry f) :=
  (B.bends f e).filter fun i =>
    B.arm ((B.pick f i).extra e) = B.arm ((B.pick f i).atEnd e 1)

theorem exceptions (e : Bool) : (B.bends f e).card ≤ (B.charged f e).card + 2 := by
  apply except_extremes _ _ (fun i => (B.pick f i).key e)
  · intro i j eq
    by_contra ne
    exact (B.pick f i).key_ne e (B.pick f j) (fun g => ne (Subtype.ext g)) eq
  · intro i hi j l lo up
    have ne : i.val ≠ j.val := fun eq => lo.ne (congrArg (fun t => (B.pick f t).key e)
      (Subtype.ext eq).symm)
    have ne' : i.val ≠ l.val := fun eq => up.ne (congrArg (fun t => (B.pick f t).key e)
      (Subtype.ext eq))
    exact Finset.mem_filter.mpr ⟨hi,(B.pick f i).bracket e (B.pick f j) (B.pick f l)
      (Finset.mem_filter.mp hi).2 ne ne' lo up⟩

theorem charge_bound (e : Bool) :
    (B.spanning f).card + (B.charged f e).card ≤ s.largest := by
  let g := fun i : B.Entry f => (B.pick f i).atEnd e 1
  let z := fun i : B.Entry f => (B.pick f i).extra e
  have gi : Function.Injective g := by
    intro i j eq
    have h : f.graph.connectedComponentMk (g i) = i.val := ((B.pick f i).run e).comp 1 (by decide)
    rw [eq] at h
    exact Subtype.ext (h.symm.trans (((B.pick f j).run e).comp 1 (by decide)))
  have zi : Function.Injective z := by
    intro i j eq
    have h : f.graph.connectedComponentMk (z i) = i.val := (B.pick f i).extra_comp e
    rw [eq] at h
    exact Subtype.ext (h.symm.trans ((B.pick f j).extra_comp e))
  let U := Finset.univ.image g
  let V := (B.charged f e).image z
  have sep : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hy
    exact (B.pick f j).extra_away e (B.pick f i) eq
  have eq : (U ∪ V).card = (B.spanning f).card + (B.charged f e).card := by
    rw [Finset.card_union_of_disjoint sep]
    unfold U V
    rw [Finset.card_image_of_injective _ gi, Finset.card_image_of_injective _ zi,
      Finset.card_univ,Fintype.card_coe]
  rw [← eq]
  by_cases pos : Nonempty (B.Entry f)
  · obtain ⟨r⟩ := pos
    apply B.arm_budget (B.arm (g r))
    intro x hx
    rcases Finset.mem_union.mp hx with u|v
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp u
      exact (B.pick f i).fixed e (B.pick f r) 1 (by decide)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp v
      exact (Finset.mem_filter.mp hi).2.trans ((B.pick f i).fixed e (B.pick f r) 1 (by decide))
  · apply B.arm_budget 0
    intro x hx
    rcases Finset.mem_union.mp hx with u|v
    · obtain ⟨i,_,_⟩ := Finset.mem_image.mp u
      exact False.elim (pos ⟨i⟩)
    · obtain ⟨i,_,_⟩ := Finset.mem_image.mp v
      exact False.elim (pos ⟨i⟩)

theorem bend_bound (e : Bool) : (B.spanning f).card + (B.bends f e).card ≤ s.largest + 2 := by
  have := B.charge_bound f e
  have := B.exceptions f e
  omega

end SquareHP.Rails.Size.Program
