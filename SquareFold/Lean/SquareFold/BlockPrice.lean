module

public import SquareFold.BlockTrial

/-! One maximal bin suffices in each reading, with a target-independent
half split. Only positive bin lengths occur in lengthsY. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v z : ℤ}

def BlockPrice (rev : Bool) (A B : Finset (Idx w)) (v : ℤ) : Prop :=
  ∀ W : ℤ, v < W → 3*((A.card:ℤ)-units A) ≤ W →
    2*blockTarget W (2*(units B:ℤ)-B.card) ≤ units A →
    ∀ r ∈ lengthsY rev A B, (r:ℤ) ≤ 2*(W-1)-B.card-(A.card-units A)+1

theorem BlockPrice.raise (a : BlockPrice rev A B v) (h : v ≤ z) :
    BlockPrice rev A B z :=
  fun W low => a W (h.trans_lt low)

theorem BlockPrice.cap {W M : ℤ} (a : BlockPrice rev A B v) (low : v < W)
    (p : Parts (lengthsY rev A B) M) :
    Parts (lengthsY rev A B) (blockCap W (units A) B.card
      (A.card-units A) (2*(units B:ℤ)-B.card) M) := by
  unfold blockCap
  split
  · rename_i h
    refine ⟨p.pos,fun r m => le_min (p.cap r m) ?_⟩
    have := a W low h.1 h.2 r m
    omega
  exact p

theorem block_price (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, BlockPrice rev (arms w c).1 (arms w c).2 (score c f) := by
  let A := (arms w c).1
  let B := (arms w c).2
  by_cases ne : (armA rev A).Nonempty
  · obtain ⟨u,h,hi⟩ := Finset.exists_max_image _ (outY rev A B) ne
    have mx (r : ℕ) (mr : r ∈ lengthsY rev A B) : 0 < r ∧ r ≤ outY rev A B u := by
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp mr
      rw [Finset.mem_sort] at m
      exact ⟨(Finset.mem_filter.mp m).2,hi _ (Finset.mem_filter.mp m).1⟩
    by_cases pos : 0 < outY rev A B u
    · have d : Disjoint A B := arms_disjoint w c
      have s : Disjoint (X rev A) (X rev B) := by
        rw [Finset.disjoint_left]
        intro x i j
        obtain ⟨u,m,rfl⟩ := Finset.mem_image.mp i
        obtain ⟨v,n,e⟩ := Finset.mem_image.mp j
        exact Finset.disjoint_left.mp d m ((coord_inj rev e) ▸ n)
      obtain ⟨_,a,b⟩ := Alignment.arm_sides w c
      have p : (X rev (partY rev A B u)).Nonempty := by
        rw [← Finset.card_pos,X_card]
        exact pos
      obtain ⟨f,g⟩ := (Arc.actual_gap d h).trial (evenSpace_X a rev) (evenSpace_X b rev) p
        (Finset.image_mono _ partY_sub) s (Finset.Subset.refl _) (Finset.Subset.refl _)
      simp only [X_card,X_count] at g
      exact ⟨f,fun W low few size r m =>
        (Int.ofNat_le.mpr (mx r m).2).trans (g W low few size)⟩
    refine ⟨line w,fun _ _ _ _ r m => ?_⟩
    have := mx r m
    omega
  refine ⟨line w,fun _ _ _ _ r mr => ?_⟩
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp mr
  rw [Finset.mem_sort] at m
  exact (ne ⟨_,(Finset.mem_filter.mp m).1⟩).elim

theorem blocks_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, ∀ rev, BlockPrice rev (arms w c).1 (arms w c).2 (score c f) := by
  obtain ⟨f,a⟩ := block_price w c false
  obtain ⟨g,b⟩ := block_price w c true
  refine ⟨selectFold c f g,fun rev => ?_⟩
  rw [select_score]
  cases rev
  · exact a.raise (le_max_left _ _)
  exact b.raise (le_max_right _ _)

end SquareFold.Units
