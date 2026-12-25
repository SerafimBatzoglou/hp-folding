module
public import TriAPX.Whole

/-! Charge all alternating blocks lost by restricting to clean
components, including every failure from a split alternating block. -/
@[expose] public section
namespace TriAPX.Fold
open Finset

variable {w : Word} {f : Fold w} {C D : Finset Site}

theorem heads_disjoint (a : Clean f.ports f.black C) (b : Clean f.ports f.black D)
    (ne : C ≠ D) : Disjoint (f.heads C) (f.heads D) :=
  disjoint_left.mpr fun _ hi hj => ne (a.unique b (mem_filter.mp hi).2 (mem_filter.mp hj).2)

theorem head_count (cap : Isolated w) {F : Finset (Finset Site)}
    (c : ∀ C ∈ F, Clean f.ports f.black C) :
    (F.biUnion f.heads).card = 6 * F.card := by
  have d : (↑F : Set (Finset Site)).PairwiseDisjoint f.heads := by
    intro C hC D hD ne
    exact heads_disjoint (c _ hC) (c _ hD) ne
  rw [card_biUnion d, sum_const_nat (m := 6) (fun C hC => six_heads cap (c C hC)),
    Nat.mul_comm]

theorem omission_bound (cap : Isolated w)
    {F : Finset (Finset Site)} (a : Selection f.ports f.black ∅ F) :
    (starts w \ F.biUnion f.heads).card ≤ 11 * deficit f := by
  have sub : F.biUnion f.heads ⊆ starts w :=
    biUnion_subset.mpr fun _ _ => filter_subset ..
  have h := card_sdiff_add_card_eq_card sub
  rw [head_count cap (fun C hc => (a.clean C hc).1)] at h
  have k := a.cost
  rw [f.ports_count cap,f.loss_eq_deficit cap,f.card_black,inter_empty,card_empty] at k
  omega

/-- Section 2 up to identification of the individual pairs.
Every retained component contains six whole blocks. The doubled
deficit equals twice U-S, giving the factor 22. -/
theorem retain (f : Fold w) (cap : Isolated w) :
    ∃ F : Finset (Finset Site),
      (∀ C ∈ F, Clean f.ports f.black C ∧ f.Whole C ∧ (f.heads C).card = 6) ∧
      (↑F : Set (Finset Site)).PairwiseDisjoint f.heads ∧
      (starts w \ F.biUnion f.heads).card ≤ 11 * deficit f := by
  obtain ⟨F,a⟩ := (f.external cap).select ∅
  refine ⟨F,?_,?_,omission_bound cap a⟩
  · intro C hc
    have h := (a.clean C hc).1
    exact ⟨h,whole_clean cap h,six_heads cap h⟩
  intro C hc D hd ne
  exact heads_disjoint (a.clean C hc).1 (a.clean D hd).1 ne

end TriAPX.Fold
