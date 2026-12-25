module

public import SquareFold.SwingCut
public import SquareFold.BinCount

/-! Isolated centers and midpoints of the reverse grouping of Y.
In particular the upper endpoint of each double is a bin label. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP SquareFold.Units Alignment
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {x y : ℤ}

def free (rev : Bool) (A B : Finset (Idx w)) :=
  X rev (centers A ∩ isolated A B)

def mids (rev : Bool) (B : Finset (Idx w)) :=
  (pairs (Y rev B)).image (fun z => -2-z)

theorem free_sub (p : x ∈ free rev A B) :
    x ∈ X rev (centers A) ∧ x ∈ X rev (isolated A B) :=
  ⟨Finset.image_mono _ Finset.inter_subset_left p,Finset.image_mono _ Finset.inter_subset_right p⟩

theorem enough (rev : Bool) (A B : Finset (Idx w)) :
    (isolated A B).card + units A ≤ (free rev A B).card + A.card := by
  rw [free,X_card]
  have u : centers A ∪ isolated A B ⊆ A :=
    Finset.union_subset (center_sub A) (Finset.filter_subset _ _)
  have := Finset.card_le_card u
  have := Finset.card_union_add_card_inter (centers A) (isolated A B)
  rw [center_card] at this
  omega

theorem mid_count (rev : Bool) (B : Finset (Idx w)) :
    (mids rev B).card + units B = B.card := by
  rw [mids,Finset.card_image_of_injective _ (by intro x y e; dsimp at e; omega)]
  simpa only [Y_card,Y_count] using pair_count (Y rev B)

theorem mid_endpoints (p : y ∈ mids rev B) :
    y-1 ∈ X rev B ∧ y+1 ∈ X rev B ∧ y+1 ∈ armB rev B := by
  obtain ⟨z,i,rfl⟩ := Finset.mem_image.mp p
  rw [show -2-z-1 = -1-(z+2) by omega,show -2-z+1 = -1-z by omega]
  refine ⟨reflected.mp (finish i),reflected.mp (start i),?_⟩
  rw [armB,reflected,sub_sub_cancel]
  exact pair_head i

theorem cross_gap (s : Sides A B) (d : Disjoint A B)
    (p : x ∈ free rev A B) (q : y ∈ mids rev B) :
    (x-y)%2 = 0 ∧ (x+4 ≤ y ∨ y+4 ≤ x) ∧
    x+4 ≤ y+Sites.period w ∧ y+4 ≤ x+Sites.period w := by
  obtain ⟨a,u⟩ := free_sub p
  obtain ⟨i,j,_⟩ := mid_endpoints q
  have := s.distance a (signed_flip i)
  have := s.distance a (signed_flip j)
  have := Arc.sep_coord d u i
  have := Arc.sep_coord d u j
  omega

theorem same_room {A B : Finset (Idx w)} (p : x ∈ X rev A) (q : y ∈ X rev B) :
    y+4 ≤ x + Sites.period w := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp p
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp q
  cases rev <;> simp [coord,Sites.period] <;> omega

theorem tight_sites (s : Sides A B) (d : Disjoint A B) (rev : Bool) :
    Tight (Sites.period w) (free rev A B ∪ mids rev B) := by
  intro x p y q lt
  obtain ⟨b,l,r⟩ := s
  have side : Sides A B := ⟨b,l,r⟩
  rcases Finset.mem_union.mp p with p|p <;> rcases Finset.mem_union.mp q with q|q
  · have a := (free_sub p).1
    have c := (free_sub q).1
    have := evenSpace_X ((center_sub A).trans l) rev x a y c
    exact ⟨⟨side.spaced rev _ a _ c lt,by omega⟩,same_room a c⟩
  · have := cross_gap side d p q
    exact ⟨⟨by omega,by omega⟩,by omega⟩
  · have := cross_gap side d q p
    exact ⟨⟨by omega,by omega⟩,by omega⟩
  have a := (mid_endpoints p).1
  have c := (mid_endpoints q).1
  have := evenSpace_X r rev _ a _ c
  have := same_room a c
  obtain ⟨u,i,rfl⟩ := Finset.mem_image.mp p
  obtain ⟨v,j,rfl⟩ := Finset.mem_image.mp q
  have := separate i j
  exact ⟨⟨by omega,by omega⟩,by omega⟩

theorem groups {R : Finset (Idx w)} (a : A ⊆ R) (c : B ⊆ R) (rev : Bool) :
    let T := free rev A B ∪ mids rev B
    Group (Sites.board rev R) T false (mids rev B) ∧ Group (Sites.board rev R) T true (free rev A B) := by
  have present (z : ℤ) (m : z ∈ X rev B) : (Sites.board rev R).hit z := by
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp m
    exact Sites.physical rev (c h)
  refine ⟨⟨Finset.subset_union_right,fun _ p =>
    ⟨present _ (mid_endpoints p).1,present _ (mid_endpoints p).2.1⟩⟩,
    Finset.subset_union_left,?_⟩
  intro x m
  obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp (free_sub m).1
  exact Sites.physical rev (a (center_sub A h))

end SquareFold.Swing
