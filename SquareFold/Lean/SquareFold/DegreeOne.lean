module

public import SquareFold.OverlapIsolation

/-! Exact isolated counts for the two arms. A marked site without a mark
in the other direction is opposite a long first site, including the
case of a fully marked double. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP

theorem long_first_iff {s t : Finset ℤ} {x : ℤ} :
    x ∈ long s t ∪ longBoth s t ↔ x ∈ marks s t ∧ x-2 ∉ s := by
  simp only [Finset.mem_union,long,longBoth,firstOnly,both,firsts,Finset.mem_filter]
  have : x-2 ∈ pairs s → x-2 ∈ s := start
  tauto

theorem one_direction (s t : Finset ℤ) :
    (marks s t \ otherMarks s t).card = (long t s).card + (longBoth t s).card := by
  have dis : Disjoint (long t s) (longBoth t s) := by
    rw [Finset.disjoint_left]
    intro x h k
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp k).1).2
  rw [← Finset.card_union_of_disjoint dis]
  apply Finset.card_bij (fun x _ => -x)
  · intro x h
    obtain ⟨i,n⟩ := Finset.mem_sdiff.mp h
    obtain ⟨m,b⟩ := Finset.mem_filter.mp i
    exact long_first_iff.mpr ⟨Finset.mem_filter.mpr ⟨b,by simpa using m⟩,
      fun a => n (Finset.mem_filter.mpr ⟨m,a⟩)⟩
  · intro x _ y _ eq
    exact neg_injective eq
  intro y h
  obtain ⟨i,n⟩ := long_first_iff.mp h
  obtain ⟨m,b⟩ := Finset.mem_filter.mp i
  refine ⟨-y,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨b,by simpa using m⟩,?_⟩,by simp⟩
  intro k
  exact n (by simpa using (Finset.mem_filter.mp k).2)

variable {w : Word}

theorem union_exact (s t : Finset (Idx w)) (C D : Idx w → ℤ)
    (inj : Function.Injective C)
    (bond : ∀ i j, Along i j ↔ C i + D j = 0 ∨ C i + D j = -2) :
    let a := s.image C
    let b := t.image D
    (marks a b ∪ otherMarks a b).card + (isolated s t).card = s.card := by
  let lost := s.filter fun i => ∃ j ∈ t, Along i j
  have eq : lost.card = (marks (s.image C) (t.image D) ∪
      otherMarks (s.image C) (t.image D)).card := by
    apply Finset.card_bij (fun i _ => C i)
    · intro i h
      obtain ⟨a,j,b,e⟩ := Finset.mem_filter.mp h
      exact incident (Finset.mem_image_of_mem C a) (Finset.mem_image_of_mem D b) ((bond i j).mp e)
    · exact fun _ _ _ _ e => inj e
    intro x h
    have m : x ∈ s.image C ∧ ∃ j ∈ t, x + D j = 0 ∨ x + D j = -2 := by
      rcases Finset.mem_union.mp h with l|r
      · obtain ⟨a,b⟩ := Finset.mem_filter.mp l
        obtain ⟨j,n,d⟩ := Finset.mem_image.mp b
        exact ⟨a,j,n,Or.inl (by omega)⟩
      obtain ⟨a,b⟩ := Finset.mem_filter.mp r
      obtain ⟨j,n,d⟩ := Finset.mem_image.mp b
      exact ⟨a,j,n,Or.inr (by omega)⟩
    obtain ⟨a,j,b,e⟩ := m
    obtain ⟨i,k,rfl⟩ := Finset.mem_image.mp a
    exact ⟨i,Finset.mem_filter.mpr ⟨k,j,b,(bond i j).mpr e⟩,rfl⟩
  dsimp only
  rw [← eq]
  exact Finset.card_filter_add_card_filter_not _

theorem y_image (rev : Bool) (t : Finset (Idx w)) :
    Y rev t = t.image (fun i => -1-coord rev i) := by
  rw [Y,X,reflect,Finset.image_image]
  rfl

theorem degree_one (rev : Bool) (s t : Finset (Idx w)) :
    let a := X rev s
    let b := Y rev t
    let p := matrix a b
    let q := ((marks a b).card:ℤ)
    p.B + p.m + (edges s t).card + (isolated s t).card = q + s.card ∧
    p.A + p.n + (edges s t).card + (isolated t s).card = q + t.card := by
  have l := union_exact s t (coord rev) (fun i => -1-coord rev i) (coord_inj _) (by
    intro i j
    cases rev <;> simp only [coord,Along,Bool.false_eq_true,↓reduceIte] <;> omega)
  have r := union_exact t s (fun i => -1-coord rev i) (coord rev)
    (by intro i j h; dsimp only at h; exact coord_inj rev (by omega)) (by
    intro i j
    cases rev <;> simp only [coord,Along,Bool.false_eq_true,↓reduceIte] <;> omega)
  dsimp only at l r
  rw [← y_image,← X] at l r
  have x := Finset.card_sdiff_add_card (marks (X rev s) (Y rev t)) (otherMarks (X rev s) (Y rev t))
  have y := Finset.card_sdiff_add_card (marks (Y rev t) (X rev s)) (otherMarks (Y rev t) (X rev s))
  rw [one_direction] at x
  rw [one_direction,other_symm] at y
  have := all_marks rev s t
  simp only [matrix]
  omega

end SquareFold.Units
