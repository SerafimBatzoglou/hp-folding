module

public import CubicHP.SplitSource

/-! It suffices to use a bounded-degree edge expander separately
    on each variable, including the empty and singleton fibers. -/
@[expose] public section
namespace CubicHP.Clause.Edges

variable {l m e D H : ℕ} {F : Formula l m} (E : Edges F e)

structure Local (D H : ℕ) : Prop where
  degree : ∀ i, (E.incident i).card ≤ D
  small : ∀ v, ∀ U ⊆ fiber F v, 2*U.card ≤ (fiber F v).card → U.card ≤ H*(E.cut U).card

theorem slice (v : Fin m) (T : Finset (Occ l)) :
    T ∩ fiber F v = T.filter (fun i => F.var i = v) := by
  ext
  simp [fiber]

theorem cut_slice (v : Fin m) (T : Finset (Occ l)) :
    E.cut (T ∩ fiber F v) = (E.cut T).filter (fun j => F.var (E.dst j) = v) := by
  ext j
  simp only [cut,slice,Finset.mem_filter,Finset.mem_univ,true_and,E.same]
  tauto

theorem card_slices {α : Type} (T : Finset α) (f : α → Fin m) :
    (∑ v, (T.filter (fun i => f i = v)).card) = T.card := by
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

variable {E}
theorem Local.expands (h : E.Local D H) : E.Expands D H := by
  refine ⟨h.degree,fun T ht => ?_⟩
  have le := Finset.sum_le_sum (s := Finset.univ)
    (fun v _ => h.small v (T ∩ fiber F v) Finset.inter_subset_right (ht v))
  simp only [cut_slice] at le
  simp only [slice] at le
  rw [card_slices,← Finset.mul_sum,card_slices (E.cut T) (fun j => F.var (E.dst j))] at le
  exact le

end CubicHP.Clause.Edges
