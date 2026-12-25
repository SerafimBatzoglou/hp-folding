module

public import SquareFold.MixedGroups

/-! Keep all doubles. When filling the remaining slots, first
take singletons from the designated set of sites. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Alignment Swing Swing.Arcs
variable {w : Word} {B : Finset (Idx w)} {rev : Bool} {G : Finset ℤ} {n : ℕ}

theorem represented (g : G ⊆ X rev B) :
    G.card ≤ 2*(reps (mids rev B) G).card + (reps (singles rev B) G).card := by
  let D := reps (mids rev B) G
  let S := reps (singles rev B) G
  have sub : G ⊆ (D.image (·-1) ∪ D.image (·+1)) ∪ S.image (·-1) := by
    intro x m
    rcases covered_precise (g m) with ⟨y,i,j|j⟩|⟨y,i,j⟩
    · have h : y ∈ D := Finset.mem_filter.mpr ⟨i,.inl (j.symm ▸ m)⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,h,j⟩))
    · have h : y ∈ D := Finset.mem_filter.mpr ⟨i,.inr (j.symm ▸ m)⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,h,j⟩))
    have h : y ∈ S := Finset.mem_filter.mpr ⟨i,.inl (j.symm ▸ m)⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,h,j⟩)
  rw [two_mul]
  exact ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) Finset.card_image_le)

theorem choose_for (low : B.card-units B ≤ n) (high : n ≤ units B) (g : G ⊆ X rev B) :
    ∃ V ⊆ tokens rev B, V.card = n ∧
      (V ∩ singles rev B).card ≤ n-(mids rev B).card ∧
      G.card ≤ 2*(reps V G).card + (B.card-2*n) := by
  let D := mids rev B
  let S := singles rev B
  let R := reps S G
  have md : D.card + units B = B.card := mid_count rev B
  have ms : S.card + B.card = 2*units B := (token_count rev B).2
  have rr : R.card ≤ S.card := Finset.card_le_card reps_sub
  have ds : Disjoint D S := separate_types rev B
  obtain ⟨H,h,size⟩ := Finset.exists_subset_card_eq (min_le_left R.card (n-D.card))
  obtain ⟨T,p,q,t⟩ := Finset.exists_subsuperset_card_eq
    (h.trans reps_sub) (show H.card ≤ n-D.card by omega) (by omega)
  have dt : Disjoint D T := ds.mono_right q
  have m : (D ∪ T).card = n := by rw [Finset.card_union_of_disjoint dt]; omega
  refine ⟨D ∪ T,Finset.union_subset_union (Finset.Subset.refl _) q,m,?_,?_⟩
  · have i : (D ∪ T) ∩ S ⊆ T := by
      intro x j
      obtain ⟨k,s⟩ := Finset.mem_inter.mp j
      exact (Finset.mem_union.mp k).resolve_left (fun v => Finset.disjoint_left.mp ds v s)
    exact (Finset.card_le_card i).trans_eq t
  have u : reps D G ∪ H ⊆ reps (D ∪ T) G := by
    intro x i
    rcases Finset.mem_union.mp i with j|j
    · obtain ⟨a,b⟩ := Finset.mem_filter.mp j
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ a,b⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (p j),(Finset.mem_filter.mp (h j)).2⟩
  have z := Finset.card_le_card u
  rw [Finset.card_union_of_disjoint (ds.mono reps_sub (h.trans reps_sub))] at z
  have c : G.card ≤ 2*(reps D G).card + R.card := represented g
  omega

open Large
variable {A D : Finset (Idx w)} {W : ℤ} {a k L : ℕ}

theorem selected_cap (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (e : Enough A B W n a k L)
    (keep : B.card-units B ≤ n) (stop : Stop n a k L) :
    ∀ j ∈ lengthsY rev A B, j ≤ 2*L+(B.card-2*n) := by
  intro j i
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp i
  rw [Finset.mem_sort] at m
  have sub : X rev (partY rev A B z) ⊆ X rev B := Finset.image_mono _ partY_sub
  obtain ⟨V,T,nv,small,c⟩ := choose_for keep e.tokens sub
  have v := (rank_bound s d l r low e T nv small stop (Finset.mem_filter.mp m).1).1
  rw [X_card] at c
  exact c.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 v) _)

theorem selected_pair (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (e : Enough A B W n a k L)
    (keep : B.card-units B ≤ n) (grid : GapGrid n a k L) :
    PairLimit (lengthsY rev A B) (2*(L:ℤ)+((B.card-2*n:ℕ):ℤ)) := by
  rw [PairLimit,lengthsY,bins,List.pairwise_map]
  apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
  intro u i z j ne
  rw [Finset.mem_sort] at i j
  have dis : Disjoint (partY rev A B u) (partY rev A B z) := by
    apply Finset.disjoint_left.mpr
    exact fun _ p q => ne ((Finset.mem_filter.mp p).2.symm.trans (Finset.mem_filter.mp q).2)
  have sub : X rev (partY rev A B u ∪ partY rev A B z) ⊆ X rev B :=
    Finset.image_mono _ (Finset.union_subset partY_sub partY_sub)
  obtain ⟨V,T,nv,small,c⟩ := choose_for keep e.tokens sub
  have v := (rank_bound s d l r low e T nv small grid.1 (Finset.mem_filter.mp i).1).2
    z (Finset.mem_filter.mp j).1 ne grid
  rw [X_card,Finset.card_union_of_disjoint dis,X,Finset.image_union,reps_union] at c
  have bound : outY rev A B u + outY rev A B z ≤ 2*L+(B.card-2*n) :=
    c.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((Finset.card_union_le _ _).trans v)) _)
  omega

end SquareFold.Mixed
