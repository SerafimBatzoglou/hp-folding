module

public import SquareFold.ArcSites

/-! Count a double once whenever either endpoint belongs to S.
Charge unrepresented doubles to two distinct sites outside S. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units
variable {V S T : Finset ℤ} {n : ℤ}

def reps (V S : Finset ℤ) := V.filter fun x => x-1 ∈ S ∨ x+1 ∈ S

theorem reps_sub : reps V S ⊆ V := Finset.filter_subset _ _

theorem reps_union (V S T : Finset ℤ) :
    reps V (S ∪ T) = reps V S ∪ reps V T := by
  ext x
  simp only [reps,Finset.mem_filter,Finset.mem_union]
  tauto

theorem reps_card (p : Tight n V) (ends : ∀ x ∈ V, x-1 ∈ T ∧ x+1 ∈ T)
    (s : S ⊆ T) :
    S.card + 2*V.card ≤ T.card + 2*(reps V S).card := by
  let D := V \ reps V S
  let L := D.image (fun x => x-1)
  let R := D.image (fun x => x+1)
  have sub : D ⊆ V := Finset.sdiff_subset
  have f : L ∪ R ⊆ T \ S := by
    intro x m
    rcases Finset.mem_union.mp m with i|i
    · obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
      exact Finset.mem_sdiff.mpr ⟨(ends y (sub j)).1,fun h =>
        (Finset.mem_sdiff.mp j).2 (Finset.mem_filter.mpr ⟨sub j,.inl h⟩)⟩
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact Finset.mem_sdiff.mpr ⟨(ends y (sub j)).2,fun h =>
      (Finset.mem_sdiff.mp j).2 (Finset.mem_filter.mpr ⟨sub j,.inr h⟩)⟩
  have d : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x i j
    obtain ⟨y,a,rfl⟩ := Finset.mem_image.mp i
    obtain ⟨z,k,e⟩ := Finset.mem_image.mp j
    have := (p z (sub k) y (sub a) (by omega)).1.1
    omega
  have h := Finset.card_le_card f
  rw [Finset.card_union_of_disjoint d, Finset.card_sdiff_of_subset s] at h
  unfold L R D at h
  rw [Finset.card_image_of_injective _ (by intro x y e; dsimp at e; omega),
    Finset.card_image_of_injective _ (by intro x y e; dsimp at e; omega),
    Finset.card_sdiff_of_subset reps_sub] at h
  have := Finset.card_le_card s
  omega

theorem reps_pair (p : Tight n V) (ends : ∀ x ∈ V, x-1 ∈ T ∧ x+1 ∈ T)
    {R : Finset ℤ} (s : S ⊆ T) (r : R ⊆ T) (d : Disjoint S R)
    (one : T.card = 2*V.card + 1)
    (l : 9 ≤ S.card) (h : 9 ≤ R.card) (sum : 20 ≤ S.card + R.card) :
    4 ≤ (reps V S).card ∧ 4 ≤ (reps V R).card ∧
    10 ≤ (reps V S).card + (reps V R).card := by
  have := reps_card p ends s
  have := reps_card p ends r
  have j := reps_card p ends (Finset.union_subset s r)
  rw [Finset.card_union_of_disjoint d,reps_union] at j
  have := Finset.card_union_le (reps V S) (reps V R)
  omega

end SquareFold.Swing.Arcs
