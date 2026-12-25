module

public import SquareHP.Visits

/-! Count components by the number of degree-two sites of one color that
    they contain. Empty fibers need not be materialized. -/
@[expose] public section
namespace SquareHP.Fold
open scoped Classical
variable {w : Word} (f : Fold w)

noncomputable def fullSide (b : Bool) : Finset (HPos w) :=
  Finset.univ.filter fun i => evenIdx i.val = b ∧ f.Full i

@[simp] theorem mem_fullSide {i : HPos w} {b : Bool} :
    i ∈ f.fullSide b ↔ evenIdx i.val = b ∧ f.Full i := by
  simp [fullSide]

theorem full_count (cap : Capped w) (b : Bool) :
    (side w b).card ≤ (f.fullSide b).card + f.gap b := by
  have inc : side w b ⊆ (f.fullSide b).image Subtype.val ∪ f.damaged b := by
    intro i hi
    obtain ⟨a,e⟩ := mem_side.mp hi
    have up := f.degree_le cap a
    by_cases h : (f.mates i).card = 2
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨i,a⟩,f.mem_fullSide.mpr ⟨e,h⟩,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,by omega⟩)
  exact (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le (f.damage_bound cap b)))

noncomputable def hit (b : Bool) := (f.fullSide b).image f.graph.connectedComponentMk

noncomputable def members (b : Bool) (c : f.graph.ConnectedComponent) :=
  (f.fullSide b).filter fun i => f.graph.connectedComponentMk i = c

theorem mem_members {b : Bool} {c : f.graph.ConnectedComponent} {i : HPos w} :
    i ∈ f.members b c ↔
      (evenIdx i.val = b ∧ f.Full i) ∧ f.graph.connectedComponentMk i = c := by
  rw [members,Finset.mem_filter,f.mem_fullSide]

theorem full_total (b : Bool) :
    (f.fullSide b).card = ∑ c ∈ f.hit b, (f.members b c).card :=
  Finset.card_eq_sum_card_image _ _

noncomputable def rich (b : Bool) (n : ℕ) :=
  (f.hit b).filter fun c => n ≤ (f.members b c).card

theorem count_rich (cap : Capped w) (b : Bool) (n : ℕ)
    (limit : ∀ c, (f.members b c).card ≤ n+1) :
    (side w b).card ≤ n * Nat.card f.graph.ConnectedComponent +
      (f.rich b (n+1)).card + f.gap b := by
  have eq : (f.rich b (n+1)).card =
      ∑ c ∈ f.hit b, (if n+1 ≤ (f.members b c).card then 1 else 0) := by
    rw [← Finset.sum_filter]
    simp [rich]
  have h : (f.fullSide b).card ≤ n*(f.hit b).card + (f.rich b (n+1)).card := by
    have a : n*(f.hit b).card = ∑ _ ∈ f.hit b, n := by simp [mul_comm]
    rw [f.full_total,eq,a,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    have := limit c
    split <;> omega
  have le : (f.hit b).card ≤ Nat.card f.graph.ConnectedComponent := by
    let _ := Fintype.ofFinite f.graph.ConnectedComponent
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  exact (f.full_count cap b).trans (Nat.add_le_add_right
    (h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left n le) _)) _)

end SquareHP.Fold
