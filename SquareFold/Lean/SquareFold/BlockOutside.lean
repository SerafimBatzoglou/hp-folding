module

public import SquareFold.BlockSplit

/-! In the order beginning at v, take the Y prefix through the last
bin site and the suffix from the first one. The only site possibly
lost from both is v-1, just before the new cut. -/
@[expose] public section
namespace SquareFold.Units.Arc

variable {s t R : Finset ℤ} {u v p q : ℤ}

def front (t : Finset ℤ) (v q : ℤ) := t.filter fun y => ¬ lt v q y
def back (t : Finset ℤ) (v p : ℤ) := t.filter fun y => ¬ lt v y p ∧ y ≠ v-1

theorem front_clip (h : EvenSpace t) (v q : ℤ) :
    2*(count (front t v q):ℤ)-(front t v q).card ≤ 2*(count t:ℤ)-t.card+2 := by
  apply clip_singles (t := front t v q) h (Finset.filter_subset _ _) (v-1) q
  intro y m a b
  simp only [front,Finset.mem_filter,start m,finish m,true_and]
  unfold lt
  omega

theorem back_clip (h : EvenSpace t) (n : v ∉ t) (p : ℤ) :
    2*(count (back t v p):ℤ)-(back t v p).card ≤ 2*(count t:ℤ)-t.card+2 := by
  apply clip_singles (t := back t v p) h (Finset.filter_subset _ _) (v-2) (p-1)
  intro y m i j
  have l : y ≠ v := fun e => n (e ▸ start m)
  have r : y+2 ≠ v := fun e => n (e ▸ finish m)
  simp only [back,Finset.mem_filter,start m,finish m,true_and]
  unfold lt
  omega

theorem total_outside (sub : R ⊆ t) (m : p ∈ R)
    (ext : ∀ y ∈ R, ¬ lt v y p ∧ ¬ lt v q y)
    (iso : ∀ y ∈ R, y+1 ≠ v) :
    t.card + R.card ≤ (front t v q).card + (back t v p).card + 1 := by
  have dup : R ⊆ front t v q ∩ back t v p := by
    intro y i
    obtain ⟨a,b⟩ := ext _ i
    have := iso _ i
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨sub i,b⟩,
      Finset.mem_filter.mpr ⟨sub i,a,by omega⟩⟩
  have cov : t ⊆ (front t v q ∪ back t v p) ∪ {v-1} := by
    intro y i
    have := (ext _ m).2
    simp only [front,back,Finset.mem_union,Finset.mem_filter,i,true_and,Finset.mem_singleton]
    by_cases b : y = v-1
    · exact Or.inr b
    by_cases a : lt v q y
    · exact Or.inl (Or.inr ⟨fun h => this (trans a h),b⟩)
    exact Or.inl (Or.inl a)
  have := Finset.card_le_card dup
  have z := (Finset.card_le_card cov).trans (Finset.card_union_le _ _)
  rw [Finset.card_singleton] at z
  have := Finset.card_union_add_card_inter (front t v q) (back t v p)
  omega

structure Safe (s t : Finset ℤ) : Prop where
  ordered : ∃ k, ∀ x ∈ s, ∀ y ∈ t, lt k y x
  free : ∀ x ∈ s, ∀ y ∈ t, y ≠ x+1 ∧ y+1 ≠ x

theorem Gap.early_safe (g : Gap s R u) (h : EvenSpace s)
    (a : v ∈ heads s) (b : p ∈ R) (t : Finset ℤ) :
    Safe (early s u v) (back t v p) := by
  constructor
  · refine ⟨p,?_⟩
    intro x i y j
    have := g.early_lt h a i b
    have := (Finset.mem_filter.mp j).2.1
    unfold lt at *
    omega
  intro x i y j
  have := g.early_lt h a i b
  have := (Finset.mem_filter.mp j).2
  have := (g.space _ b _ (Finset.mem_filter.mp i).1).2
  unfold lt at *
  omega

theorem Gap.late_safe (g : Gap s R u) (h : EvenSpace s)
    (a : v ∈ heads s) (b : q ∈ R) (n : v ∉ t) :
    Safe (late s u v) (front t v q) := by
  constructor
  · refine ⟨v,?_⟩
    intro x i y j
    have := g.lt_late h a i b
    have := (Finset.mem_filter.mp j).2
    unfold lt at *
    omega
  intro x i y j
  have c : y ≠ v := fun e => n (e ▸ (Finset.mem_filter.mp j).1)
  have := g.lt_late h a i b
  have := (Finset.mem_filter.mp j).2
  have := (g.space _ b _ (Finset.mem_filter.mp i).1).2
  unfold lt at *
  omega

end SquareFold.Units.Arc
