module

public import SquareFold.SwingOwners

/-! A physical two-run witness for either reading. Selection between
legal folds is by their actual scores on the original sites. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP SquareFold.Units

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool}

def Price (rev : Bool) (A B : Finset (Idx w)) (z : ℤ) :=
  (lengthsX rev A B).length = 2 →
    ∀ W : ℤ, z < W → W ≤ 2*((B.card:ℤ)-units B) →
      ((isolated A B).card:ℤ) ≤ A.card-units A + allowance W (B.card-units B)

theorem Price.raise {z z' : ℤ} (h : Price rev A B z) (le : z ≤ z') :
    Price rev A B z' := fun two W low => h two W (le.trans_lt low)

theorem price (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, Price rev (arms w c).1 (arms w c).2 (score c f) := by
  let A := (arms w c).1
  let B := (arms w c).2
  have d : Disjoint A B := arms_disjoint w c
  have s : Alignment.Sides A B := Alignment.arm_sides w c
  have un : A ∪ B = selected w c := by
    unfold A B arms selected
    dsimp only
    split
    · rfl
    exact Finset.union_comm _ _
  by_cases two : (lengthsX rev A B).length = 2
  case neg => exact ⟨line w,fun h => (two h).elim⟩
  obtain ⟨u,v,uv,labels⟩ := two_labels two
  obtain ⟨a,g⟩ := groups (Finset.subset_union_left.trans (le_of_eq un))
    (Finset.subset_union_right.trans (le_of_eq un)) rev
  obtain ⟨f,h⟩ := two_blocks (b := Sites.board rev (selected w c))
    (tight_sites s d rev) a g u v (by
      intro x hx y hy
      obtain ⟨mx,p⟩ := Finset.mem_filter.mp hx
      obtain ⟨my,q⟩ := Finset.mem_filter.mp hy
      obtain ⟨x',i,rfl⟩ := Finset.mem_image.mp mx
      obtain ⟨y',j,rfl⟩ := Finset.mem_image.mp my
      exact split_order d uv labels j i (iff_of_true q p)) (by
      intro x hx y hy
      obtain ⟨mx,p⟩ := Finset.mem_filter.mp hx
      obtain ⟨my,q⟩ := Finset.mem_filter.mp hy
      obtain ⟨x',i,rfl⟩ := Finset.mem_image.mp mx
      obtain ⟨y',j,rfl⟩ := Finset.mem_image.mp my
      exact split_order d uv labels j i (iff_of_false q p))
  refine ⟨Drawing.restoreWalk rev f,?_⟩
  change Price rev A B _
  intro _ W low many
  unfold score at low
  rw [Drawing.restore_paid] at low
  have eq : (B.card:ℤ)-units B = (mids rev B).card := by have := mid_count rev B; omega
  rw [eq] at many ⊢
  have := h W (by change (paid f (Drawing.readSites rev (selected w c)):ℤ) < W; omega) many
  have := enough rev A B
  omega

def Prices (A B : Finset (Idx w)) (z : ℤ) := ∀ rev, Price rev A B z

theorem witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, Prices (arms w c).1 (arms w c).2 (score c f) := by
  obtain ⟨f,a⟩ := price w c false
  obtain ⟨g,b⟩ := price w c true
  refine ⟨selectFold c f g,fun rev => ?_⟩
  rw [select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Swing
