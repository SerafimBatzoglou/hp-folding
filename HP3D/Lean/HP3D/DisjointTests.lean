module

public import HP3D.IsolatedEnd

/-! Finite families of tests with unique codes have additive probabilities. Each product need only certify a sufficient condition. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

def family {α : Type} (s : Finset α) (p : α → Event) (z : Scene) := ∃ i ∈ s, p i z
theorem family_prob {α : Type} (L : Limit) (s : Finset α) (p : α → Event) (key : Scene → α)
    (u : ∀ᶠ z in bulk, ∀ i ∈ s, p i z → i = key z) :
    prob L (family s p) = ∑ i ∈ s, prob L (p i) := by
  induction s using Finset.induction_on with
  | empty =>
    unfold prob flag family
    simp only [notMem_empty,false_and,exists_false,ite_false,sum_empty,const]
  | @insert i s n ih =>
    have d : Split (family (insert i s) p) (p i) (family s p) := by
      filter_upwards [u] with z e
      refine ⟨by simp [family],?_⟩
      rintro a ⟨j,b,c⟩
      have y := (e i (mem_insert_self ..) a).trans (e j (mem_insert_of_mem b) c).symm
      exact n (y.symm ▸ b)
    rw [d.count L,sum_insert n,ih (u.mono fun z e j b => e j (mem_insert_of_mem b))]

theorem enough_rate {α : Type} (L : Limit) (s : Finset α) (p : α → Event)
    (key : Scene → α) (q : Event)
    (u : ∀ᶠ z in bulk, ∀ i ∈ s, p i z → i = key z ∧ q z) :
    (∑ i ∈ s, prob L (p i)) ≤ prob L q := by
  rw [← family_prob L s p key (u.mono fun z e i g h => (e i g h).1)]
  apply compare L (Fixed.flag _) (Fixed.flag _)
  filter_upwards [u] with z e
  by_cases h : family s p z
  · obtain ⟨i,b,t⟩ := h
    rw [flag,ite_eq_left (show family s p z from ⟨i,b,t⟩),flag,ite_eq_left (e i b t).2]
  rw [flag,ite_eq_right h]
  exact flag_ge ..

theorem product_sum {α : Type} (s : Finset α) (f : α → Bool → ℝ) :
    Sample.neutral (fun d => ∑ i ∈ s, f i d) = ∑ i ∈ s, Sample.neutral (f i) := by
  unfold Sample.neutral
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]

end Scene
end
end HP3D.Profile
