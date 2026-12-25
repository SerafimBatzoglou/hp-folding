module

public import SquareFold.OuterEdges

/-! The special h−1 bound uses the first marked unit in the
linear word. No modular predecessor is permitted across the padding. -/
@[expose] public section
namespace SquareFold.Units
variable {s t : Finset ℤ} {x : ℤ}

theorem mixed_full (h : x ∈ mixedPair s t) : x-2 ∈ both s t := by
  obtain ⟨sec,op⟩ := Finset.mem_filter.mp h
  obtain ⟨m,pair⟩ := Finset.mem_filter.mp sec
  have a : x-2 ∈ marks s t := Finset.mem_filter.mpr
    ⟨start pair,by rw [show -(x-2)= -x+2 by omega]; exact finish op⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨a,fun e => prior e pair⟩,pair,
    by rw [show x-2+2=x by omega]; exact m⟩

theorem mixed_opposite (h : x ∈ mixedPair s t) : -x ∈ both t s := by
  have := mixed_full (mixed_rev h)
  rwa [show -x+2-2= -x by omega] at this

theorem earliest (eq : (mixedPair s t).card = (firsts t s).card)
    (pos : 0 < (firsts s t).card) : (near s t 2).card < (firsts s t).card := by
  have surj : reflect 0 (mixedPair s t) = firsts t s := by
    apply Finset.eq_of_subset_of_card_le
    · intro y h
      rw [reflect,Finset.mem_image] at h
      obtain ⟨z,hz,rfl⟩ := h
      rw [zero_sub]
      exact (Finset.mem_filter.mp (mixed_opposite hz)).1
    rw [reflect_card,eq]
  let x := (firsts s t).min' (Finset.card_pos.mp pos)
  have hx : x ∈ firsts s t := Finset.min'_mem _ _
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (show near s t 2 ⊆ firsts s t from
    Finset.inter_subset_left)).mpr
  refine ⟨x,hx,?_⟩
  intro h
  have e := (in_near.mp h).2
  rw [← surj,reflected,show 0-(2-x)=x-2 by omega] at e
  have prev := (Finset.mem_filter.mp (mixed_full e)).1
  have lt : x ≤ x-2-2 := Finset.min'_le _ _ prev
  omega

theorem near_three (s t : Finset ℤ) :
    ((near s t 2).card:ℤ) ≤ (matrix s t).stops := by
  have ⟨a,b⟩ := near_bounds s t
  have ⟨c,d⟩ := near_bounds t s
  rw [near_symm t s] at c
  rw [near_symm t s,near_symm t s] at d
  have e := near_one s t
  have f := first_count s t
  have g := first_count t s
  have i := total s t
  have j := total t s
  rw [marks_symm t s] at j
  dsimp only [Middle.Matrix.stops,Middle.Matrix.firstFirst,matrix] at e ⊢
  split
  · rename_i special
    have p := earliest (s := s) (t := t) (by omega) (by omega)
    omega
  omega

end SquareFold.Units
