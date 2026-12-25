module

public import SquareFold.SiteComplete

/-! Fix one family of centers in both readings. Use the singleton
or last member of each reverse unit. The omitted first members
meet every edge of length two in the selected parity. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP

variable {w : Word} {A B : Finset (Idx w)} {i j : Idx w}

def centers (A : Finset (Idx w)) :=
  A.filter fun i => coord true i ∉ pairs (X true A)

theorem center_sub (A : Finset (Idx w)) : centers A ⊆ A := Finset.filter_subset _ _

theorem center_coords (A : Finset (Idx w)) :
    X true (centers A) = X true A \ pairs (X true A) := by
  ext z
  rw [X,Finset.mem_image,Finset.mem_sdiff,X,Finset.mem_image]
  constructor
  · rintro ⟨i,m,rfl⟩
    obtain ⟨g,h⟩ := Finset.mem_filter.mp m
    exact ⟨⟨i,g,rfl⟩,h⟩
  rintro ⟨⟨i,g,rfl⟩,h⟩
  exact ⟨i,Finset.mem_filter.mpr ⟨g,h⟩,rfl⟩

theorem center_card (A : Finset (Idx w)) : (centers A).card = units A := by
  rw [← X_count true A,← X_card true,center_coords,Finset.card_sdiff_of_subset (fun _ h => start h)]
  rfl

theorem no_next {z : ℤ} (h : z ∈ X true (centers A)) :
    z+2 ∉ X true (centers A) := by
  rw [center_coords,Finset.mem_sdiff] at h ⊢
  intro q
  exact h.2 ((criterion _ _).mpr ⟨h.1,q.1,q.2⟩)

theorem centers_single (A : Finset (Idx w)) : units (centers A) = units A := by
  have e : pairs (X true (centers A)) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun _ h => no_next (start h) (finish h)
  rw [← X_count true (centers A),count,e,Finset.card_empty,Nat.sub_zero,X_card,center_card]

theorem center_gap (a : i ∈ centers A) (b : j ∈ centers A) : i.val+2 ≠ j.val := by
  have u : coord true i ∈ X true (centers A) := Finset.mem_image_of_mem _ a
  have v : coord true j ∈ X true (centers A) := Finset.mem_image_of_mem _ b
  intro e
  exact no_next v ((show coord true i = coord true j+2 by
    simp only [coord,↓reduceIte]; omega) ▸ u)

/-- The first site of each forward cluster is retained. A later
site is retained exactly when the site two steps earlier was not. -/
theorem center_forward : i ∈ centers A ↔ i ∈ A ∧ ¬ ∃ j ∈ centers A, j.val+2=i.val := by
  constructor
  · intro h
    exact ⟨center_sub A h,fun ⟨_,j,e⟩ => center_gap j h e⟩
  rintro ⟨h,g⟩
  apply Finset.mem_filter.mpr
  refine ⟨h,fun p => ?_⟩
  have v : coord true i+2 ∈ X true (centers A) := by
    rw [center_coords]
    exact Finset.mem_sdiff.mpr ⟨finish p,apart p⟩
  obtain ⟨j,m,e⟩ := Finset.mem_image.mp v
  exact g ⟨j,m,by simp only [coord,↓reduceIte] at e; omega⟩

theorem center_edges (A B : Finset (Idx w)) :
    (edges (centers A) B).card ≤ min (edges A B).card B.card := by
  apply le_min
  · apply Finset.card_le_card
    intro p hp
    obtain ⟨m,x⟩ := Finset.mem_filter.mp hp
    obtain ⟨a,b⟩ := Finset.mem_product.mp m
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨center_sub A a,b⟩,x⟩
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  intro p hp q hq e
  obtain ⟨m,x⟩ := Finset.mem_filter.mp hp
  obtain ⟨n,y⟩ := Finset.mem_filter.mp hq
  have i := (Finset.mem_product.mp m).1
  have j := (Finset.mem_product.mp n).1
  have := center_gap i j
  have := center_gap j i
  rw [e] at x
  unfold Along at x y
  exact Prod.ext (Fin.ext (by omega)) e

end SquareFold.Units
