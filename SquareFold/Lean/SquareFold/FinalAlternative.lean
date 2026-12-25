module

public import SquareFold.FinalSat
public import SquareFold.FinalOffset
public import SquareFold.FinalJoint

/-! A partner group of nine forces a four-reference interval.
On the same wheel, every pair of center slots then has sum at
most seven. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Alignment Swing Swing.Arcs Large
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u z W : ℤ}

theorem if_large (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (small : W ≤ 22)
    (num : units A = 26) (sites : B.card = 30) (amount : units B = 16)
    (h : u ∈ armA rev A) (big : 9 ≤ outY rev A B u) :
    PairLimit (lengthsX rev A B) (7 + lost A B) := by
  let U := X rev (centers A)
  have C : U ⊆ X rev (centers A) := Finset.Subset.refl _
  have nu : U.card = 26 := by rw [show U = X rev (centers A) from rfl,X_card,center_card,num]
  let V := mids rev B
  have T : V ⊆ tokens rev B := Finset.subset_union_left
  have nv : V.card = 14 := by unfold V; have := mid_count rev B; omega
  have hp : 4 ≤ Sites.period w := by unfold Sites.period; omega
  have vt : Tight (Sites.period w) V := fun _ i _ j => tight_tokens s rev _ (T i) _ (T j)
  obtain ⟨x,p⟩ := listing (U := U) (fun _ i _ j => tight_centers s rev _ (C i) _ (C j)) hp (by omega)
  obtain ⟨v,q⟩ := listing vt hp (by omega)
  let R := listed s l r C T p q
  have cost : 2*W+((V ∩ singles rev B).card:ℤ) ≤ 4*(11:ℤ) := by
    rw [Finset.disjoint_iff_inter_eq_empty.mp (separate_types rev B),Finset.card_empty]
    omega
  have st : X rev (partY rev A B u) ⊆ X rev B := Finset.image_mono _ partY_sub
  have g := reps_card vt (T := X rev B) (fun _ t =>
    ⟨(mid_endpoints t).1,(mid_endpoints t).2.1⟩) st
  rw [X_card,X_card] at g
  change 9 ≤ (partY rev A B u).card at big
  have size : 4 ≤ (placed rev A B V u u).card := by
    rw [placed,lift_card vt (by omega) reps_sub]
    omega
  obtain ⟨i,j,f⟩ := block_at s d C T p q h h (Finset.card_pos.mp (by omega))
  have jump : i+3 ≤ j := by have := f.count; omega
  let t := q.toLine.cut u+i
  have flat : Rows.Clear x (fun j => v (V.card+j)) t (t+3) := by
    intro a
    have z := f.clear a
    have m := (q.view_mono u).monotone jump
    unfold Listing.view at z m
    dsimp only [t]
    rw [show V.card+(q.toLine.cut u+i) = q.toLine.cut u+V.card+i by omega,
      show V.card+(q.toLine.cut u+i+3) = q.toLine.cut u+V.card+(i+3) by omega]
    omega
  have both {a b} (ha : a ∈ armB rev B) (hb : b ∈ armB rev B) :
      (oneBin rev A B a ∪ oneBin rev A B b).card ≤ 7 := by
    have sub (c) : oneBin rev A B c ⊆ U := Finset.image_mono _ Finset.inter_subset_left
    obtain ⟨i,hi,pl⟩ := place s d l r C T p q ha (Finset.Subset.refl _) (sub a)
    obtain ⟨j,hj,pr⟩ := place s d l r C T p q hb (Finset.Subset.refl _) (sub b)
    obtain ⟨one,two⟩ := R.joint_bound low (by decide : 11 ≤ 16) cost (z := 7)
      (by rw [nv,nu]; exact FinalJoint.grid) flat hi hj
    by_cases same : i = j
    · subst j
      exact ((pl.union pr).card (Finset.union_subset (sub a) (sub b)) p).trans one
    exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add (pl.card (sub a) p) (pr.card (sub b) p)).trans (two same))
  rw [PairLimit,lengthsX,bins,List.pairwise_map]
  apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
  intro a e b i ne
  rw [Finset.mem_sort] at e i
  have m := picked_size rev A B ne
  rw [picked,joined,Finset.inter_union_distrib_left,X,Finset.image_union] at m
  change (outX rev A B a:ℤ)+outX rev A B b ≤
    ((oneBin rev A B a ∪ oneBin rev A B b).card:ℤ)+lost A B at m
  have := both (Finset.mem_filter.mp e).1 (Finset.mem_filter.mp i).1
  omega

theorem alternative (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (small : W ≤ 22)
    (num : units A = 26) (sites : B.card = 30) (amount : units B = 16) :
    PairLimit (lengthsX rev A B) (7 + lost A B) ∨
    ∀ j ∈ lengthsY rev A B, j ≤ 8 := by
  by_cases e : ∃ u ∈ armA rev A, 9 ≤ outY rev A B u
  · obtain ⟨u,h,big⟩ := e
    exact .inl (if_large s d l r low small num sites amount h big)
  right
  intro j i
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp i
  rw [Finset.mem_sort] at m
  exact le_of_not_gt (fun g => e ⟨u,(Finset.mem_filter.mp m).1,g⟩)

end SquareFold.Mixed
