module

public import SquareFold.PlainNext

/-! In a physical reading the next partner site after a plain
center cannot be one step away, even when that site would be
the first site of a double. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareFold.Units
variable {C T : Finset ℤ} {x y : ℤ}

theorem mem_center (d : Disjoint C T) (h : Sum.inl x ∈ ordered C T) : x ∈ C := by
  rw [← (inventories d).2.1, List.mem_toFinset]
  exact List.mem_filterMap.mpr ⟨_,h,rfl⟩

theorem plain_center (d : Disjoint C T) (h : 0 < net (ordered C T))
    (p : x ∈ (pieces (ordered C T)).map Piece.plain) : x ∈ C := by
  obtain ⟨a,i,rfl⟩ := List.mem_map.mp p
  obtain ⟨_,r,_⟩ := plain_successor h i
  exact mem_center d (r.mem_iff.mpr List.mem_cons_self)

theorem plain_intervenes (d : Disjoint C T) (h : 0 < net (ordered C T))
    (p : x ∈ (pieces (ordered C T)).map Piece.plain) (t : y ∈ T) (a : x < y) :
    ∃ z ∈ C, x < z ∧ z ≤ y := by
  obtain ⟨u,i,rfl⟩ := List.mem_map.mp p
  obtain ⟨R,r,q⟩ := plain_successor h i
  have s := r.map site
  rw [last_order,List.map_cons,site] at s
  obtain ⟨z,S,e,l,b⟩ := sorted_next (C ∪ T).sortedLT_sort.pairwise s
    ((Finset.mem_sort _).mpr (Finset.mem_union_right _ t)) a
  rcases q with rfl|⟨w,U,rfl⟩
  · simp at e
  rw [List.map_cons,site] at e
  obtain ⟨rfl,_⟩ := List.cons.inj e
  exact ⟨_,mem_center d (r.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)),l,b⟩

def FourApart (C : Finset ℤ) :=
  ∀ x ∈ C, ∀ z ∈ C, x < z → x+4 ≤ z

theorem plain_gap (d : Disjoint C (tips T)) (h : 0 < net (ordered C (tips T)))
    (f : FourApart C) (p : x ∈ (pieces (ordered C (tips T))).map Piece.plain) :
    x+1 ∉ T := by
  intro e
  have t : ∃ y ∈ tips T, x < y ∧ y ≤ x+3 := by
    by_cases q : x+1 ∈ pairs T
    · exact ⟨_,Finset.mem_sdiff.mpr ⟨finish q,apart q⟩,by omega,by omega⟩
    exact ⟨_,Finset.mem_sdiff.mpr ⟨e,q⟩,by omega,by omega⟩
  obtain ⟨y,j,l,b⟩ := t
  obtain ⟨z,k,a,c⟩ := plain_intervenes d h p j l
  have := f _ (plain_center d h p) z k a
  omega

end SquareFold.Alignment
