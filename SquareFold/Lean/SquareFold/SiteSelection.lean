module

public import SquareFold.SiteFrame

/-! Specialize the integer frame to the actual selection. Swapping
the arms by unit count and changing the reading preserve the frame. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP SquareFold.Units

variable {w : Word} {s t : Finset (Idx w)} {rev k : Bool} {i : Idx w}

theorem of_side (h : i ∈ side w k) (rev : Bool) :
    coord rev i%2 = if k then 0 else 1 := by
  rw [← (mem_side.mp h).2]
  unfold evenIdx coord
  split_ifs <;> simp_all only [decide_eq_true_eq] <;> omega

theorem frame_of (rev : Bool) (u : s ⊆ side w k) (v : t ⊆ side w (!k)) :
    Frame (X rev s) (Y rev t) (period w) (board rev (s ∪ t)).hit := by
  have rep (x : ℤ) (h : x ∈ carrier (X rev s) (Y rev t)) :
      ∃ j ∈ s ∪ t, coord rev j=x := by
    rw [carrier,Y,twice,X,X,← Finset.image_union] at h
    exact Finset.mem_image.mp h
  have par (x : ℤ) (h : x ∈ X rev s ∪ Y rev t) : x%2 = if k then 0 else 1 := by
    rcases Finset.mem_union.mp h with g|g
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp g
      exact of_side (u hj) _
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp (reflected.mp g)
    have := of_side (v hj) rev
    cases k <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at * <;>
      omega
  refine ⟨?_,(board rev (s ∪ t)).plus,?_,?_,(board rev (s ∪ t)).even,
    (board rev (s ∪ t)).pos⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := rep x hx
    exact physical _ hj
  · intro x hx y hy
    have := par x hx
    have := par y hy
    omega
  intro x hx y hy
  obtain ⟨j,hj,rfl⟩ := rep x hx
  obtain ⟨l,hl,rfl⟩ := rep y hy
  have := j.isLt
  have := l.isLt
  unfold period coord
  split <;> omega

theorem selected_frame (w : Word) (c : ℕ) (rev : Bool) :
    Frame (X rev (arms w c).1) (Y rev (arms w c).2) (period w)
      (board rev (selected w c)).hit := by
  have a : leftSites w c ⊆ side w (smallColor w) := first_sub _ _
  have r : rightSites w c ⊆ side w (!smallColor w) := first_sub _ _
  simp only [arms]
  split
  · exact frame_of rev a r
  unfold selected
  rw [Finset.union_comm]
  exact frame_of rev r (by simpa using a)

end SquareFold.Sites
