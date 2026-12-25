module

public import SquareFold.WeightTrial
public import SquareFold.BlockPrice

/-! One maximal bin suffices in each reading, with a target-independent
half split. Only positive bin lengths occur in lengthsY. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v z : ℤ}

def WeightPrice (rev : Bool) (A B : Finset (Idx w)) (v : ℤ) : Prop :=
  ∀ W : ℤ, v < W → 3*((A.card:ℤ)-units A) ≤ W →
    2*(W+(2*(units B:ℤ)-B.card)+3) ≤ (units A:ℤ)+A.card →
    ∀ r ∈ lengthsY rev A B, (r:ℤ) ≤ 2*(W-1)-B.card-(A.card-units A)+1

theorem WeightPrice.raise (a : WeightPrice rev A B v) (h : v ≤ z) :
    WeightPrice rev A B z :=
  fun W low => a W (h.trans_lt low)

theorem WeightPrice.cap {W M : ℤ} (a : WeightPrice rev A B v) (b : BlockPrice rev A B v) (low : v < W)
    (p : Parts (lengthsY rev A B) M) :
    Parts (lengthsY rev A B) (balanced W (units A) B.card
      (A.card-units A) (2*(units B:ℤ)-B.card) M) := by
  unfold balanced
  split
  · rename_i h
    refine ⟨p.pos,fun r m => le_min (p.cap r m) ?_⟩
    rcases h.2 with old|extra
    · exact b W low h.1 old r m
    exact a W low h.1 (by omega) r m
  exact p

theorem weight_price (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, WeightPrice rev (arms w c).1 (arms w c).2 (score c f) := by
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
      obtain ⟨f,g⟩ := (Arc.actual_gap d h).weight_trial (evenSpace_X a rev) (evenSpace_X b rev) p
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

def MassPrice (A B : Finset (Idx w)) (v : ℤ) :=
  ∀ rev, RetainPrice rev A B v ∧ WeightPrice rev A B v

theorem MassPrice.raise (p : MassPrice A B v) (a : v ≤ z) :
    MassPrice A B z :=
  fun rev => ⟨(p rev).1.raise a,(p rev).2.raise a⟩

theorem mass_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, MassPrice (arms w c).1 (arms w c).2 (score c f) := by
  obtain ⟨a,i⟩ := retain_price w c false
  obtain ⟨b,j⟩ := retain_price w c true
  obtain ⟨d,k⟩ := weight_price w c false
  obtain ⟨e,l⟩ := weight_price w c true
  refine ⟨selectFold c (selectFold c a b) (selectFold c d e),?_⟩
  rw [select_score,select_score,select_score]
  intro rev
  cases rev
  · exact ⟨i.raise (by omega),k.raise (by omega)⟩
  exact ⟨j.raise (by omega),l.raise (by omega)⟩

end SquareFold.Units
