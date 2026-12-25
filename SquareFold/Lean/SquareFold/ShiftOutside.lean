module

public import SquareFold.ShiftCut

/-! The two different cuts cover every Y site. A skipped double has
a marked middle site, counted twice in addition to the entire bin. -/
@[expose] public section
namespace SquareFold.Units.Arc
variable {s t R : Finset ℤ} {u v w p q : ℤ}

theorem Gap.shift_outside (g : Gap s R u) (h : EvenSpace s)
    (sub : R ⊆ t) (d : Disjoint s t)
    (a : v ∈ heads s) (b : w ∈ heads s)
    (e : slot (heads s) (u+1) w = slot (heads s) (u+1) v + 1)
    (ok : v ∈ pairs s → v+1 ∈ t)
    (i : p ∈ R) (j : q ∈ R) (ext : ∀ y ∈ R, ¬ lt v y p ∧ ¬ lt v q y) :
    t.card + R.card + mass s v ≤ (front t v q).card + (back t w p).card + 1 := by
  have ne : w ≠ v := by rintro rfl; omega
  have order (y : ℤ) (hy : y ∈ R) : lt v w y := by
    have z := g.space y hy
    apply (after_owner g.head a b (g.owner y hy) (z _ (head_mem b)).1
      (z _ (head_mem a)).1 (z _ (head_mem g.head)).1).mpr
    intro k
    have := strict b k
    omega
  have wp := order _ i
  have wq := order _ j
  have pq := (ext _ i).2
  have dup : R ⊆ front t v q ∩ back t w p := by
    intro y m
    obtain ⟨l,r⟩ := ext _ m
    have := order _ m
    have := (g.space _ m _ (head_mem b)).2.2
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨sub m,r⟩,
      Finset.mem_filter.mpr ⟨sub m,?_⟩⟩
    unfold lt at *
    omega
  have cov : t ⊆ front t v q ∪ back t w p := by
    intro y m
    have yv : y ≠ v := fun eq => Finset.disjoint_left.mp d (head_mem a) (eq ▸ m)
    simp only [front,back,Finset.mem_union,Finset.mem_filter,m,true_and]
    unfold lt at *
    omega
  have pay : R.card + mass s v ≤ (front t v q ∩ back t w p).card + 1 := by
    unfold mass
    split
    · rename_i pair
      have add : insert (v+1) R ⊆ front t v q ∩ back t w p := by
        apply Finset.insert_subset_iff.mpr
        refine ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨ok pair,?_⟩,
          Finset.mem_filter.mpr ⟨ok pair,?_⟩⟩,dup⟩
        · unfold lt at *
          omega
        have := h _ (head_mem a) _ (head_mem b)
        have z : w ≠ v+2 := fun eq => (Finset.mem_filter.mp b).2
          (by rwa [show w-2=v by omega])
        unfold lt at *
        omega
      have n : v+1 ∉ R := fun m => (g.space _ m _ (head_mem a)).2.1 rfl
      have := Finset.card_le_card add
      rw [Finset.card_insert_of_notMem n] at this
      omega
    have := Finset.card_le_card dup
    omega
  have := Finset.card_le_card cov
  have := Finset.card_union_add_card_inter (front t v q) (back t w p)
  omega

end SquareFold.Units.Arc
