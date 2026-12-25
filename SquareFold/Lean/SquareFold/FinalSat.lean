module

public import SquareFold.FinalMargins
public import SquareFold.FinalFirm
public import SquareFold.MixedGap14A25K11Z6

/-! Two partner groups together have at most thirteen sites at
14 doubles and 25 or more centers. Fourteen sites would require
both sites of each of six doubles, contradicting the firm grid. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Alignment Swing Swing.Arcs Large
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u z W : ℤ}
    {U V : Finset ℤ} {x v : ℕ → ℤ}

def placed (rev : Bool) (A B : Finset (Idx w)) (V : Finset ℤ) (u z : ℤ) :=
  (reps V (X rev (partY rev A B z))).image (lift (Sites.period w) u)

theorem located {z} (i : z ∈ armA rev A) :
    start w rev ≤ z ∧ z < start w rev+Sites.period w :=
  ⟨(inside (head_mem i)).1.le,(inside (head_mem i)).2⟩

theorem block_at (s : Sides A B) (d : Disjoint A B)
    (C : U ⊆ X rev (centers A)) (T : V ⊆ tokens rev B)
    (p : Listing (Sites.period w) U x) (q : Listing (Sites.period w) V v)
    (h : u ∈ armA rev A) (i : z ∈ armA rev A) :
    Block x (q.view u) V.card (placed rev A B V u z) := by
  intro ne
  obtain ⟨_,left,_⟩ := s
  have cu := within_centers C
  have vu := within_tokens T
  exact p.span q (cu.fits (located h)) (vu.fits (located h)) reps_sub (Finset.image_nonempty.mp ne)
    (vacant cu vu (Arc.actual_gap d i) (evenSpace_X left rev)
      (C.trans (Finset.image_mono _ (center_sub A))) h)

theorem strict_pair (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (small : W ≤ 22)
    (num : 25 ≤ units A) (sites : B.card = 30) (amount : units B = 16) :
    PairLimit (lengthsY rev A B) 13 := by
  rw [PairLimit,lengthsY,bins,List.pairwise_map]
  apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
  intro u j z m ne
  rw [Finset.mem_sort] at j m
  have h := (Finset.mem_filter.mp j).1
  have i := (Finset.mem_filter.mp m).1
  obtain ⟨U,C,nu⟩ := Finset.exists_subset_card_eq
    (show 25 ≤ (X rev (centers A)).card by rw [X_card,center_card]; exact num)
  let V := mids rev B
  have T : V ⊆ tokens rev B := Finset.subset_union_left
  have nv : V.card = 14 := by unfold V; have := mid_count rev B; omega
  have hp : 4 ≤ Sites.period w := by unfold Sites.period; omega
  have vt : Tight (Sites.period w) V := fun _ i _ j => tight_tokens s rev _ (T i) _ (T j)
  obtain ⟨x,p⟩ := listing (U := U) (fun _ i _ j => tight_centers s rev _ (C i) _ (C j)) hp (by omega)
  obtain ⟨v,q⟩ := listing vt hp (by omega)
  let R := build_rows s l r C T p q (q.toLine.cut u)
  have cost : 2*W+((V ∩ singles rev B).card:ℤ) ≤ 4*(11:ℤ) := by
    rw [Finset.disjoint_iff_inter_eq_empty.mp (separate_types rev B),Finset.card_empty]
    omega
  have ord := ordered (within_tokens T) (Arc.actual_gap d h) (Arc.actual_gap d i) ne (located i)
  have left := block_at s d C T p q h h
  have right := block_at s d C T p q h i
  have cap := R.two_groups low (by decide : 11 ≤ 16) cost (z := 6)
    (by rw [nv,nu]; exact gaps14_25_11_6) left right ord
  let G := X rev (partY rev A B u ∪ partY rev A B z)
  have sub : G ⊆ X rev (isolated B A) :=
    Finset.image_mono _ (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have dis : Disjoint (partY rev A B u) (partY rev A B z) := by
    apply Finset.disjoint_left.mpr
    exact fun _ t e => ne ((Finset.mem_filter.mp t).2.symm.trans (Finset.mem_filter.mp e).2)
  have total : G.card = outY rev A B u + outY rev A B z := by
    rw [show G = X rev (partY rev A B u ∪ partY rev A B z) from rfl,X_card,
      Finset.card_union_of_disjoint dis]; rfl
  have eq : (reps V G).image (lift (Sites.period w) u) =
      placed rev A B V u u ∪ placed rev A B V u z := by
    unfold G placed X
    rw [Finset.image_union,reps_union,Finset.image_union]
  have used := Finset.card_union_le (placed rev A B V u u) (placed rev A B V u z)
  rw [← eq,lift_card vt (by omega) reps_sub] at used
  by_contra! big
  have sat : B.card+2*(reps V G).card ≤ G.card+2*V.card := by omega
  have wide := wide_lift s d C p u sub sat
  rw [eq] at wide
  have dec := R.margin_count low (by decide : 11 ≤ 16) cost (z := 5)
    (by rw [nv,nu]; exact FinalFirm.grid) left right ord
    (fun _ t => wide _ (Finset.mem_union_left _ t))
    (fun _ t => wide _ (Finset.mem_union_right _ t))
  have g := reps_card vt (T := X rev B) (fun _ t =>
    ⟨(mid_endpoints t).1,(mid_endpoints t).2.1⟩)
    (sub.trans (Finset.image_mono _ (Finset.filter_subset _ _)))
  have orig : (X rev B).card = B.card := X_card rev B
  rw [orig] at g
  omega

end SquareFold.Mixed
