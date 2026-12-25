module

public import SquareFold.RunPriority

/-! Use only one maximal bin per arm, choosing the best available
doubles on both sides of each trial. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v : ℤ}

def Priority (rev : Bool) (A B : Finset (Idx w)) (v : ℤ) :=
  (∀ y ∈ armB rev B, (bestRun A B (outX rev A B y):ℤ) ≤ v) ∧
  (∀ x ∈ armA rev A, (bestRun B A (outY rev A B x):ℤ) ≤ v)

theorem Priority.raise {z : ℤ} (p : Priority rev A B v) (h : v ≤ z) : Priority rev A B z :=
  ⟨fun _ m => (p.1 _ m).trans h,fun _ m => (p.2 _ m).trans h⟩

theorem priority_witness (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, Priority rev (arms w c).1 (arms w c).2 (score c f) := by
  let A := (arms w c).1
  let B := (arms w c).2
  have d : Disjoint A B := arms_disjoint w c
  have left : ∃ f : Fold w, ∀ y ∈ armB rev B,
      (bestRun A B (outX rev A B y):ℤ) ≤ score c f := by
    by_cases ne : (armB rev B).Nonempty
    · obtain ⟨y,m,h⟩ := Finset.exists_max_image _ (outX rev A B) ne
      obtain ⟨f,b⟩ := prefer_left (c := c) (Finset.Subset.refl _) (Finset.Subset.refl _) d m
      exact ⟨f,fun z hz => (Int.ofNat_le.mpr (bestRun_mono _ _ (h z hz))).trans b⟩
    exact ⟨line w,fun _ i => (ne ⟨_,i⟩).elim⟩
  have right : ∃ f : Fold w, ∀ x ∈ armA rev A,
      (bestRun B A (outY rev A B x):ℤ) ≤ score c f := by
    by_cases ne : (armA rev A).Nonempty
    · obtain ⟨x,m,h⟩ := Finset.exists_max_image _ (outY rev A B) ne
      obtain ⟨f,b⟩ := prefer_right (c := c) (Finset.Subset.refl _) (Finset.Subset.refl _) d m
      exact ⟨f,fun z hz => (Int.ofNat_le.mpr (bestRun_mono _ _ (h z hz))).trans b⟩
    exact ⟨line w,fun _ i => (ne ⟨_,i⟩).elim⟩
  obtain ⟨f,l⟩ := left
  obtain ⟨g,r⟩ := right
  refine ⟨selectFold c f g,?_⟩
  rw [select_score]
  exact ⟨fun _ m => le_max_of_le_left (l _ m),fun _ m => le_max_of_le_right (r _ m)⟩

theorem Priority.peaks (p : Priority rev A B v) : Peaks rev A B v := by
  constructor
  · intro y m
    have := p.1 y m
    unfold bestRun bonus at this
    omega
  intro x m
  have := p.2 x m
  unfold bestRun bonus at this
  omega

end SquareFold.Units
