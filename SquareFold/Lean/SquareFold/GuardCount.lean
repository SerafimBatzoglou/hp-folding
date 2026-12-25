module

public import SquareFold.ArcBinOrder
public import SquareFold.Guarded

/-! Record singly and doubly represented midpoints separately.
Each missing endpoint consumes one of the unused Y sites. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units
open Sites (Board)
variable {U V S T : Finset ℤ} {n : ℤ}

def fullReps (V S : Finset ℤ) := V.filter fun x => x-1 ∈ S ∧ x+1 ∈ S

theorem full_sub : fullReps V S ⊆ reps V S := by
  intro x m
  obtain ⟨a,b,_⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨a,Or.inl b⟩

theorem reps_precise (p : Tight n V) (ends : ∀ x ∈ V, x-1 ∈ T ∧ x+1 ∈ T)
    (s : S ⊆ T) :
    S.card + 2*V.card ≤ T.card + (reps V S).card + (fullReps V S).card := by
  let L := V.filter fun x => x-1 ∈ S
  let R := V.filter fun x => x+1 ∈ S
  let A := (V \ L).image fun x => x-1
  let B := (V \ R).image fun x => x+1
  have left : L ⊆ V := Finset.filter_subset _ _
  have right : R ⊆ V := Finset.filter_subset _ _
  have cover : A ∪ B ⊆ T \ S := by
    intro x m
    rcases Finset.mem_union.mp m with h|h
    · obtain ⟨y,i,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨u,v⟩ := Finset.mem_sdiff.mp i
      exact Finset.mem_sdiff.mpr ⟨(ends y u).1,fun k => v (Finset.mem_filter.mpr ⟨u,k⟩)⟩
    obtain ⟨y,i,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨u,v⟩ := Finset.mem_sdiff.mp i
    exact Finset.mem_sdiff.mpr ⟨(ends y u).2,fun k => v (Finset.mem_filter.mpr ⟨u,k⟩)⟩
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x i j
    obtain ⟨y,a,rfl⟩ := Finset.mem_image.mp i
    obtain ⟨z,k,e⟩ := Finset.mem_image.mp j
    have := (p z (Finset.mem_sdiff.mp k).1 y (Finset.mem_sdiff.mp a).1 (by omega)).1.1
    omega
  have h := Finset.card_le_card cover
  rw [Finset.card_union_of_disjoint dis,Finset.card_sdiff_of_subset s] at h
  unfold A B at h
  rw [Finset.card_image_of_injective _ (by intro x y e; dsimp at e; omega),
    Finset.card_image_of_injective _ (by intro x y e; dsimp at e; omega),
    Finset.card_sdiff_of_subset left,Finset.card_sdiff_of_subset right] at h
  have r : reps V S = L ∪ R := by ext; simp [reps,L,R]; tauto
  have f : fullReps V S = L ∩ R := by ext; simp [fullReps,L,R]; tauto
  rw [r,f]
  have := Finset.card_union_add_card_inter L R
  have := Finset.card_le_card s
  omega

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool}

theorem full_clear (s : Alignment.Sides A B) (d : Disjoint A B)
    (sub : S ⊆ X rev (isolated B A)) :
    Clear (Sites.period w) (X rev (centers A)) (fullReps (mids rev B) S) := by
  intro x i y j
  obtain ⟨m,l,r⟩ := Finset.mem_filter.mp j
  have a : x ∈ X rev A := Finset.image_mono _ (center_sub A) i
  have := s.distance i (Alignment.signed_flip (mid_endpoints m).1)
  have := s.distance i (Alignment.signed_flip (mid_endpoints m).2.1)
  have := Arc.sep_coord d.symm (sub l) a
  have := Arc.sep_coord d.symm (sub r) a
  omega

end SquareFold.Swing.Arcs
