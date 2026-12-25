module

public import SquareFold.DegreeOne
public import SquareFold.SpacedMarks

/-! Incidences missed by the fixed centers. A nonisolated omitted site
can carry one edge per reading. Each hit on the other arm is unique. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP
variable {w : Word}

def omittedBusy (s t : Finset (Idx w)) := s \ (isolated s t ∪ centers s)

theorem omitted_count (s t : Finset (Idx w)) :
    (omittedBusy s t).card + (isolated s t \ centers s).card + units s = s.card := by
  have h : isolated s t ∪ centers s ⊆ s :=
    Finset.union_subset (Finset.filter_subset _ _) (center_sub _)
  rw [← center_card,add_assoc,Finset.card_sdiff_add_card]
  exact Finset.card_sdiff_add_card_eq_card h

theorem occupied (s t : Finset (Idx w)) :
    (edges (centers s) t).card + (isolated t s).card ≤ t.card := by
  have sub : edges (centers s) t ⊆ edges (centers s) (t \ isolated t s) := by
    intro p h
    obtain ⟨i,e⟩ := Finset.mem_filter.mp h
    obtain ⟨a,b⟩ := Finset.mem_product.mp i
    have no : p.2 ∉ isolated t s :=
      fun k => (Finset.mem_filter.mp k).2 ⟨_,center_sub _ a,e.symm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a,Finset.mem_sdiff.mpr ⟨b,no⟩⟩,e⟩
  have cut := (Finset.card_le_card sub).trans
    ((center_edges s (t \ isolated t s)).trans (min_le_right _ _))
  have iso : isolated t s ⊆ t := Finset.filter_subset _ _
  have := Finset.card_sdiff_add_card_eq_card iso
  omega

def missing (rev : Bool) (s t : Finset (Idx w)) :=
  let p := matrix (X rev s) (Y rev t)
  max p.f p.g

theorem omitted_directed (rev : Bool) (s t : Finset (Idx w)) :
    let q := ((marks (X rev s) (Y rev t)).card:ℤ)
    let v := ((marks (X rev (centers s)) (Y rev t)).card:ℤ)
    missing rev s t ≤ q-v ∧ q-v ≤ (omittedBusy s t).card := by
  have sep := separated_loss (s := X rev s) (R := X rev (centers s)) (t := Y rev t) (Finset.image_mono _ (center_sub s))
    (centers_separated rev s)
  have sub : marks (X rev s) (Y rev t) ⊆
      marks (X rev (centers s)) (Y rev t) ∪ X rev (omittedBusy s t) := by
    intro x h
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp a
    by_cases u : i ∈ centers s
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ u,b⟩)
    obtain ⟨j,n,e⟩ := Finset.mem_image.mp (reflected.mp b)
    have k : Along i j := by
      cases rev <;> simp only [coord,Along,Bool.false_eq_true,↓reduceIte] at * <;> omega
    have no : i ∉ isolated s t := fun z => (Finset.mem_filter.mp z).2 ⟨j,n,k⟩
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_sdiff.mpr ⟨m,fun z => (Finset.mem_union.mp z).elim no u⟩))
  have cut := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [X_card] at cut
  simp only [missing,matrix]
  omega

theorem omitted_limits (s t : Finset (Idx w)) :
    let u := ((edges s t).card:ℤ)
    let p := ((edges (centers s) t).card:ℤ)
    let d := ((omittedBusy s t).card:ℤ)
    missing false s t + missing true s t ≤ u-p ∧
    max (max (missing false s t) (missing true s t)) ((u-p+1)/2) ≤ d := by
  obtain ⟨a,b⟩ := omitted_directed false s t
  obtain ⟨c,e⟩ := omitted_directed true s t
  have := edge_count s t
  have := edge_count (centers s) t
  omega

def omitLimit (s t : Finset (Idx w)) : ℤ :=
  (s.card:ℤ) - units s - max (max (missing false s t) (missing true s t))
    ((((edges s t).card:ℤ)-t.card+(isolated t s).card+1)/2)

theorem free_centers (s t : Finset (Idx w)) :
    ((isolated s t \ centers s).card:ℤ) ≤ omitLimit s t ∧
    max (((isolated s t).card:ℤ)-omitLimit s t)
      ((units s:ℤ)-t.card+(isolated t s).card) ≤ (isolated (centers s) t).card := by
  have := omitted_count s t
  have := occupied s t
  have := (omitted_limits s t).2
  have a := isolated_bound (centers s) t
  rw [center_card] at a
  have eq : isolated s t ∩ centers s = isolated (centers s) t := by
    ext i
    simp only [Finset.mem_inter,isolated,Finset.mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨center_sub _ h.1,h.2⟩,h.1⟩⟩
  have b := Finset.card_sdiff_add_card_inter (isolated s t) (centers s)
  rw [eq] at b
  unfold omitLimit
  omega

end SquareFold.Units
