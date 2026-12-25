module

public import SquareFold.SharedPack
public import SquareFold.NestedGaps

/-! Apply the local estimates to just the labels over the usual
limit. The same exceptional site cannot be used in different bins. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near SquareFold.Units Large
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {j : ℕ}

theorem fiber_excess (M : Finset ℤ) (S : Finset (Idx w)) (f : Idx w → ℤ) (H k : ℕ)
    (bound : ∀ T ⊆ M, (S.filter fun x => f x ∈ T).card ≤ T.card * H + k) :
    (excess H (bins M fun z => (S.filter fun x => f x = z).card)).sum ≤ k := by
  let p := fun z => (S.filter fun x => f x = z).card
  let T := M.filter fun z => H < p z
  have sub : T ⊆ M := Finset.filter_subset _ _
  have e : ∑ z ∈ T, (p z-H) = ∑ z ∈ M, (p z-H) := by
    apply Finset.sum_subset sub
    intro z i h
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun g => h (Finset.mem_filter.mpr ⟨i,g⟩))
  have y : ∑ z ∈ T, p z ≤ T.card * H + k := by
    unfold p
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact bound T sub
  have c : ∑ _z ∈ T, H = T.card * H := Finset.sum_const_nat fun _ _ => rfl
  rw [excess,bins_map M p _ (by simp),← e,
    Finset.sum_tsub_distrib _ (fun _ h => (Finset.mem_filter.mp h).2.le),c]
  omega

theorem use_once (T : Finset ℤ) (U : Finset ℤ) (R : ℤ → Finset ℤ)
    (c : ∀ x ∈ T, (R x).card ≤ j) (s : U ⊆ T.biUnion R) :
    U.card ≤ T.card*j := by
  apply le_trans (Finset.card_le_card s)
  apply le_trans Finset.card_biUnion_le
  exact (Finset.sum_le_sum c).trans_eq (Finset.sum_const_nat fun _ _ => rfl)

theorem shared_x (c : ∀ x ∈ armB rev B, (oneBin rev A B x).card ≤ j) :
    ((excess j (lengthsX rev A B)).sum : ℤ) ≤ lost A B := by
  apply Int.ofNat_le.mpr
  apply fiber_excess
  intro T m
  let S := (isolated A B).filter fun x => ownerX rev B x ∈ T
  have fit : (X rev (centers A ∩ S)).card ≤ T.card*j := by
    apply use_once T _ (oneBin rev A B) (fun _ i => c _ (m i))
    intro x i
    obtain ⟨y,k,rfl⟩ := Finset.mem_image.mp i
    obtain ⟨h,l⟩ := Finset.mem_inter.mp k
    obtain ⟨d,e⟩ := Finset.mem_filter.mp l
    exact Finset.mem_biUnion.mpr ⟨_,e,Finset.mem_image_of_mem _ (Finset.mem_inter.mpr
      ⟨h,Finset.mem_filter.mpr ⟨d,rfl⟩⟩)⟩
  have sub : S \ centers A ⊆ isolated A B \ centers A :=
    Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Finset.Subset.rfl
  rw [X_card,Finset.inter_comm] at fit
  have := Finset.card_le_card sub
  have := Finset.card_sdiff_add_card_inter S (centers A)
  change S.card ≤ _
  omega

theorem shared_y (p : Tight (Sites.period w) (mids rev B))
    (c : ∀ x ∈ armA rev A, (reps (mids rev B) (X rev (partY rev A B x))).card ≤ j) :
    ((excess (2*j) (lengthsY rev A B)).sum : ℤ) ≤ units B - ((mids rev B).card:ℤ) := by
  have le : (mids rev B).card ≤ units B := by
    have := limits B
    have := mid_count rev B
    omega
  rw [← Nat.cast_sub le]
  apply Int.ofNat_le.mpr
  apply fiber_excess
  intro T m
  let S := (isolated B A).filter fun x => ownerY rev A x ∈ T
  let V := mids rev B
  have fit : (reps V (X rev S)).card ≤ T.card*j := by
    apply use_once T _ (fun x => reps V (X rev (partY rev A B x))) (fun _ i => c _ (m i))
    intro x i
    obtain ⟨h,k⟩ := Finset.mem_filter.mp i
    have step {y : ℤ} (a : y ∈ X rev S) (b : y = x-1 ∨ y = x+1) :
        ∃ u ∈ T, x ∈ reps V (X rev (partY rev A B u)) := by
      obtain ⟨z,l,rfl⟩ := Finset.mem_image.mp a
      obtain ⟨d,e⟩ := Finset.mem_filter.mp l
      have hit : coord rev z ∈ X rev (partY rev A B (ownerY rev A z)) :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨d,rfl⟩)
      refine ⟨ownerY rev A z,e,Finset.mem_filter.mpr ⟨h,?_⟩⟩
      rcases b with q|q
      · left; rwa [← q]
      right; rwa [← q]
    exact Finset.mem_biUnion.mpr (k.elim (fun a => step a (.inl rfl)) (fun a => step a (.inr rfl)))
  have sub : S ⊆ B := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have e : ∀ x ∈ V, x-1 ∈ X rev B ∧ x+1 ∈ X rev B :=
    fun _ a => ⟨(mid_endpoints a).1,(mid_endpoints a).2.1⟩
  have f := reps_card p e (show X rev S ⊆ X rev B from Finset.image_mono _ sub)
  rw [X_card,X_card] at f
  have := mid_count rev B
  change S.card ≤ _
  rw [show T.card * (2*j) = 2*(T.card*j) by ring]
  unfold V at fit
  omega

variable {n a top : ℕ} {D : Finset (Idx w)}

theorem shared_centers (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Low (Sites.board rev D) top)
    (size : n ≤ (mids rev B).card) (num : a ≤ units A)
    (pos : 0 < top) (many : top+1 < n) (fit : j+1 ≤ a)
    (ban : Exclusion n a top (j+1)) :
    ((excess j (lengthsX rev A B)).sum : ℤ) ≤ lost A B := by
  apply shared_x
  intro x i
  have e : (X rev (centers A)).card = units A := by rw [X_card,center_card]
  exact Nat.le_of_lt_succ ((one_bunch s d i).small (physical s d l r rev) z ban size
    (by omega) pos many fit)

theorem shared_tokens (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Low (Sites.board rev D) top)
    (size : n ≤ (mids rev B).card) (num : a ≤ units A)
    (pos : 0 < top) (many : top+1 < n) (fit : j < n)
    (stop : EmptyStop n a top j) :
    ((excess (2*j) (lengthsY rev A B)).sum : ℤ) ≤ units B - ((mids rev B).card:ℤ) :=
  shared_y (physical s d l r rev).right (nested_reps s d l r z size num pos many fit stop)

end SquareFold.Swing.Arcs
