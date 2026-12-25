module

public import SquareFold.MixedWinner
public import SquareFold.SwingSites

/-! Partner references from the actual reverse grouping. In physical
coordinates a singleton ends its cluster. Its reference is one past
its only site, just as for the first site of a double. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Alignment Swing
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {x y : ℤ}

def singles (rev : Bool) (B : Finset (Idx w)) :=
  (heads (Y rev B) \ pairs (Y rev B)).image (fun z => -z)

def tokens (rev : Bool) (B : Finset (Idx w)) := mids rev B ∪ singles rev B

theorem single_mem (p : y ∈ singles rev B) :
    -y ∈ heads (Y rev B) ∧ -y ∉ pairs (Y rev B) := by
  obtain ⟨z,i,rfl⟩ := Finset.mem_image.mp p
  rw [neg_neg]
  exact Finset.mem_sdiff.mp i

theorem double_mem (p : y ∈ mids rev B) : -2-y ∈ pairs (Y rev B) := by
  obtain ⟨z,i,rfl⟩ := Finset.mem_image.mp p
  rwa [sub_sub_cancel]

theorem separate_types (rev : Bool) (B : Finset (Idx w)) :
    Disjoint (mids rev B) (singles rev B) := by
  apply Finset.disjoint_left.mpr
  intro y i j
  apply (Finset.mem_filter.mp (single_mem j).1).2
  rw [show -y-2 = -2-y by omega]
  exact double_mem i

theorem token_count (rev : Bool) (B : Finset (Idx w)) :
    (tokens rev B).card = units B ∧
    (singles rev B).card + B.card = 2*units B := by
  have sub : pairs (Y rev B) ⊆ heads (Y rev B) := fun _ i => pair_head i
  have size : (singles rev B).card + (pairs (Y rev B)).card = units B := by
    rw [singles,Finset.card_image_of_injective _ neg_injective,
      Finset.card_sdiff_add_card_eq_card sub,card_heads,Y_count]
  have h := pair_count (Y rev B)
  rw [Y_card,Y_count] at h
  have := mid_count rev B
  rw [tokens,Finset.card_union_of_disjoint (separate_types rev B)]
  omega

theorem first_site (p : y ∈ tokens rev B) : y-1 ∈ X rev B := by
  rcases Finset.mem_union.mp p with i|i
  · exact (mid_endpoints i).1
  have h := reflected.mp (head_mem (single_mem i).1)
  rwa [show -1 - -y = y-1 by omega] at h

theorem second_site (p : y ∈ tokens rev B) (j : y ∉ singles rev B) : y+1 ∈ X rev B :=
  (mid_endpoints ((Finset.mem_union.mp p).resolve_right j)).2.1

theorem token_hit (r : B ⊆ D) (p : y ∈ tokens rev B) :
    Hit (Sites.board rev D) false (decide (y ∈ singles rev B)) y := by
  have present {t : ℤ} (m : t ∈ X rev B) : (Sites.board rev D).hit t := by
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp m
    exact Sites.physical rev (r h)
  exact ⟨present (first_site p),fun h => present (second_site p (of_decide_eq_false h))⟩

theorem no_two (p : x ∈ tokens rev B) : x+2 ∉ tokens rev B := by
  intro q
  rcases Finset.mem_union.mp p with i|i
  · rcases Finset.mem_union.mp q with j|j
    · have := separate (double_mem i) (double_mem j)
      omega
    apply (single_mem j).2
    rw [show -(x+2) = -2-x by omega]
    exact double_mem i
  obtain ⟨u,e⟩ := single_mem i
  have z : -x-2 ∉ pairs (Y rev B) := (Finset.mem_filter.mp u).2
  have k : -x-2 ∈ Y rev B := by
    rw [Y,reflected,show -1-(-x-2) = x+2-1 by omega]
    exact first_site q
  apply z
  rw [criterion,sub_add_cancel]
  exact ⟨k,head_mem u,e⟩

theorem tight_tokens (s : Sides A B) (rev : Bool) :
    Tight (Sites.period w) (tokens rev B) := by
  intro x p y q lt
  obtain ⟨_,_,r⟩ := s
  have i := first_site p
  have j := first_site q
  have := evenSpace_X r rev _ i _ j
  have ne : y ≠ x+2 := fun e => no_two p (e ▸ q)
  have := same_room i j
  exact ⟨⟨by omega,by omega⟩,by omega⟩

theorem cross (s : Sides A B) (p : x ∈ X rev (centers A)) (q : y ∈ tokens rev B) :
    (x-y)%2 = 0 ∧ x+4 ≤ y+Sites.period w ∧ y+4 ≤ x+Sites.period w := by
  have := s.distance p (signed_flip (first_site q))
  omega

theorem free_gap (s : Sides A B) (d : Disjoint A B) (p : x ∈ Swing.free rev A B)
    (q : y ∈ tokens rev B) :
    x+4 ≤ y ∨ y + (if y ∈ singles rev B then 2 else 4) ≤ x := by
  obtain ⟨a,i⟩ := free_sub p
  have := cross s a q
  have := Arc.sep_coord d i (first_site q)
  split
  · omega
  rename_i h
  have := Arc.sep_coord d i (second_site q h)
  omega

end SquareFold.Mixed
