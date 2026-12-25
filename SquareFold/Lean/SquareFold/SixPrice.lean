module

public import SquareFold.SixTrial

/-! One maximal bin suffices in each reading, with both
complementary and skipped-head splits for every target. -/
@[expose] public section
namespace SquareFold.Middle

def sixCap (W a L x k q l c : ℤ) :=
  let z := 2*(W-1)-L-x
  if 3*x ≤ W then
    if 2*sixTarget W k + 2*x-q+l < a then min c z
    else if 2*sixTarget W k ≤ a then min c (z+1) else c
  else c

end SquareFold.Middle

namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v z : ℤ}

def SixPrice (rev : Bool) (A B : Finset (Idx w)) (v : ℤ) : Prop :=
  let p := matrix (X rev A) (Y rev B)
  ∀ W : ℤ, v < W → 3*((A.card:ℤ)-units A) ≤ W →
    ∀ r ∈ lengthsY rev A B,
      (2*sixTarget W (2*(units B:ℤ)-B.card) ≤ units A →
        (r:ℤ) ≤ 2*(W-1)-B.card-(A.card-units A)+1) ∧
      (2*sixTarget W (2*(units B:ℤ)-B.card) + 2*(A.card-units A) -
        (marks (X rev A) (Y rev B)).card + (p.A+p.n) < units A →
        (r:ℤ) ≤ 2*(W-1)-B.card-(A.card-units A))

theorem SixPrice.raise (a : SixPrice rev A B v) (h : v ≤ z) :
    SixPrice rev A B z :=
  fun W low => a W (h.trans_lt low)

theorem SixPrice.cap {W M : ℤ} (a : SixPrice rev A B v) (low : v < W)
    (p : Parts (lengthsY rev A B) M) :
    let z := matrix (X rev A) (Y rev B)
    Parts (lengthsY rev A B) (sixCap W (units A) B.card
      (A.card-units A) (2*(units B:ℤ)-B.card)
      (marks (X rev A) (Y rev B)).card (z.A+z.n) M) := by
  intro z
  unfold sixCap
  dsimp only
  split
  · rename_i few
    split
    · rename_i size
      exact ⟨p.pos,fun r m => le_min (p.cap r m) ((a W low few r m).2 size)⟩
    split
    · rename_i size
      exact ⟨p.pos,fun r m => le_min (p.cap r m) ((a W low few r m).1 size)⟩
    exact p
  exact p

theorem six_price (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, SixPrice rev (arms w c).1 (arms w c).2 (score c f) := by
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
      obtain ⟨f,g⟩ := (Arc.actual_gap d h).six_trial (evenSpace_X a rev) (evenSpace_X b rev) p
        (Finset.image_mono _ partY_sub) s (Finset.Subset.refl _) (Finset.Subset.refl _)
      obtain ⟨f',g'⟩ := (Arc.actual_gap d h).six_shift (evenSpace_X a rev) (evenSpace_X b rev) p
        (Finset.image_mono _ partY_sub) s (Finset.Subset.refl _) (Finset.Subset.refl _)
      simp only [X_card,X_count] at g g'
      refine ⟨selectFold c f f',?_⟩
      rw [select_score]
      intro W low few r m
      have le := Int.ofNat_le.mpr (mx r m).2
      exact ⟨fun big => le.trans (g W (by omega) few big),
        fun big => le.trans (g' W (by omega) few big)⟩
    refine ⟨line w,fun _ _ _ r m => ?_⟩
    have := mx r m
    omega
  refine ⟨line w,fun _ _ _ r mr => ?_⟩
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp mr
  rw [Finset.mem_sort] at m
  exact (ne ⟨_,(Finset.mem_filter.mp m).1⟩).elim

def SixPrices (A B : Finset (Idx w)) (v : ℤ) := ∀ rev, SixPrice rev A B v

theorem six_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, SixPrices (arms w c).1 (arms w c).2 (score c f) := by
  obtain ⟨a,i⟩ := six_price w c false
  obtain ⟨b,j⟩ := six_price w c true
  refine ⟨selectFold c a b,?_⟩
  rw [select_score]
  intro rev
  cases rev
  · exact i.raise (le_max_left _ _)
  exact j.raise (le_max_right _ _)

end SquareFold.Units
