module

public import FccHP.Model

/-! Every backbone HP adjacency is marked, even when two share an endpoint. -/
@[expose] public section
namespace FccHP
variable {w : Word} {i j : Idx w}

def alt (i : Idx w) : Finset (Idx w) :=
  Finset.univ.filter fun j => Along i j ∧ w.get i ≠ w.get j

@[simp] theorem mem_alt : j ∈ alt i ↔ Along i j ∧ w.get i ≠ w.get j := by
  simp only [alt, Finset.mem_filter, Finset.mem_univ, true_and]

theorem alt_symm (a : j ∈ alt i) : i ∈ alt j := by
  obtain ⟨h,n⟩ := mem_alt.mp a
  exact mem_alt.mpr ⟨along_symm h, Ne.symm n⟩

theorem alt_le (i : Idx w) : (alt i).card ≤ 2 := by
  have aux : (alt i).card = ((alt i).image Fin.val).card :=
    (Finset.card_image_of_injective _ Fin.val_injective).symm
  rw [aux]
  apply le_trans _ (Finset.card_le_two (a := i.val-1) (b := i.val+1))
  apply Finset.card_le_card
  intro k hk
  obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp hk
  have a := (mem_alt.mp h).1
  simp only [Finset.mem_insert, Finset.mem_singleton]
  unfold Along at a
  omega

def marksCount (w : Word) := ∑ i ∈ hs w, (alt i).card
def doubleCount (w : Word) := (Finset.univ.filter fun i : Idx w => (alt i).card = 2).card

namespace Fold
variable (f : Fold w) {x y : Site}

def black := (hs w).image f.pos

@[simp] theorem black_pos : f.pos i ∈ f.black ↔ i ∈ hs w := by
  simp only [black, Finset.mem_image, f.unique.eq_iff, exists_eq_right]

def Opp (x y : Site) := ¬ (x ∈ f.black ↔ y ∈ f.black)
instance instDecOpp (x y : Site) : Decidable (f.Opp x y) := by
  unfold Opp; infer_instance

theorem opp_symm (a : f.Opp x y) : f.Opp y x := fun h => a h.symm

def opps (x : Site) := (star x).filter (f.Opp x)

@[simp] theorem mem_opps : y ∈ f.opps x ↔ Adj x y ∧ f.Opp x y := by
  simp only [opps, Finset.mem_filter, mem_star]

theorem opps_symm (a : y ∈ f.opps x) : x ∈ f.opps y := by
  obtain ⟨h,n⟩ := f.mem_opps.mp a
  exact f.mem_opps.mpr ⟨adj_symm h, f.opp_symm n⟩

def marks (x : Site) := (star x).filter fun y =>
  ∃ i : Idx w, f.pos i = x ∧ ∃ j ∈ alt i, f.pos j = y

theorem mem_marks :
    y ∈ f.marks x ↔ ∃ i : Idx w, f.pos i = x ∧ ∃ j ∈ alt i, f.pos j = y := by
  rw [marks, Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨i,rfl,j,h,rfl⟩
  exact mem_star.mpr (f.adj_of_along (mem_alt.mp h).1)

theorem marks_symm (a : y ∈ f.marks x) : x ∈ f.marks y := by
  obtain ⟨i,rfl,j,h,rfl⟩ := f.mem_marks.mp a
  exact f.mem_marks.mpr ⟨j,rfl,i,alt_symm h,rfl⟩

theorem marks_subset (x : Site) : f.marks x ⊆ f.opps x := by
  intro y a
  obtain ⟨i,rfl,j,h,rfl⟩ := f.mem_marks.mp a
  obtain ⟨along,diff⟩ := mem_alt.mp h
  refine f.mem_opps.mpr ⟨f.adj_of_along along, ?_⟩
  simp only [Opp, black_pos, mem_hs]
  cases hi : w.get i <;> cases hj : w.get j <;> simp_all

theorem marks_pos (i : Idx w) : f.marks (f.pos i) = (alt i).image f.pos := by
  ext y
  simp only [mem_marks, f.unique.eq_iff, exists_eq_left, Finset.mem_image]

theorem marks_card (i : Idx w) : (f.marks (f.pos i)).card = (alt i).card := by
  rw [marks_pos, Finset.card_image_of_injective _ f.unique]

theorem marks_le (x : Site) : (f.marks x).card ≤ 2 := by
  by_cases h : (f.marks x).Nonempty
  · obtain ⟨y,h⟩ := h
    obtain ⟨i,rfl,_⟩ := f.mem_marks.mp h
    rw [marks_card]
    exact alt_le i
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Include all word positions and the entire H boundary. -/
def support := Finset.univ.image f.pos ∪ f.black.biUnion star

theorem pos_mem (i : Idx w) : f.pos i ∈ f.support :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem black_subset : f.black ⊆ f.support := by
  intro x h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact f.pos_mem i

theorem left_mem (a : y ∈ f.opps x) : x ∈ f.support := by
  by_cases h : x ∈ f.black
  · exact f.black_subset h
  have hy : y ∈ f.black := by
    by_contra n
    exact (f.mem_opps.mp a).2 (iff_of_false h n)
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨y,hy,mem_star.mpr (adj_symm (f.mem_opps.mp a).1)⟩)

theorem opps_subset (x : Site) : f.opps x ⊆ f.support :=
  fun _ h => f.left_mem (f.opps_symm h)

end Fold
end FccHP
