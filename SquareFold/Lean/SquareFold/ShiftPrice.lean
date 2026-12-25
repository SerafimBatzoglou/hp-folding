module

public import SquareFold.ShiftTrial
public import SquareFold.ShiftScan

/-! One maximal bin suffices in each reading, with the two
shifted cuts at target 34. Only positive bin lengths occur in lengthsY. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v z : ℤ}

def ShiftPrice (rev : Bool) (A B : Finset (Idx w)) (v : ℤ) : Prop :=
  let p := matrix (X rev A) (Y rev B)
  v < 34 → 3*((A.card:ℤ)-units A) ≤ 34 →
    2*blockTarget 34 (2*(units B:ℤ)-B.card) + 2*(A.card-units A) -
      (marks (X rev A) (Y rev B)).card + (p.A+p.n) < units A →
    ∀ r ∈ lengthsY rev A B, (r:ℤ) ≤ 2*(34-1)-B.card-(A.card-units A)

theorem ShiftPrice.raise (a : ShiftPrice rev A B v) (h : v ≤ z) :
    ShiftPrice rev A B z :=
  fun low => a (h.trans_lt low)

theorem ShiftPrice.cap {W M : ℤ} (a : ShiftPrice rev A B v) (low : v < W)
    (p : Parts (lengthsY rev A B) M) :
    let z := matrix (X rev A) (Y rev B)
    Parts (lengthsY rev A B) (shifted W (units A) B.card
      (A.card-units A) (2*(units B:ℤ)-B.card)
      (marks (X rev A) (Y rev B)).card (z.A+z.n) M) := by
  intro z
  unfold shifted
  split
  · rename_i h
    obtain ⟨rfl,h₁,h₂⟩ := h
    exact ⟨p.pos,fun r m => le_min (p.cap r m) (a low h₁ h₂ r m)⟩
  exact p

theorem shift_price (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, ShiftPrice rev (arms w c).1 (arms w c).2 (score c f) := by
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
      obtain ⟨f,g⟩ := (Arc.actual_gap d h).shift_trial (evenSpace_X a rev) (evenSpace_X b rev) p
        (Finset.image_mono _ partY_sub) s (Finset.Subset.refl _) (Finset.Subset.refl _)
      simp only [X_card,X_count] at g
      exact ⟨f,fun low few size r m =>
        (Int.ofNat_le.mpr (mx r m).2).trans (g low few size)⟩
    refine ⟨line w,fun _ _ _ r m => ?_⟩
    have := mx r m
    omega
  refine ⟨line w,fun _ _ _ r mr => ?_⟩
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp mr
  rw [Finset.mem_sort] at m
  exact (ne ⟨_,(Finset.mem_filter.mp m).1⟩).elim

def ShiftPrices (A B : Finset (Idx w)) (v : ℤ) := ∀ rev, ShiftPrice rev A B v

theorem shift_witness (w : Word) (c : ℕ) :
    ∃ f : Fold w, ShiftPrices (arms w c).1 (arms w c).2 (score c f) := by
  obtain ⟨a,i⟩ := shift_price w c false
  obtain ⟨b,j⟩ := shift_price w c true
  refine ⟨selectFold c a b,?_⟩
  rw [select_score]
  intro rev
  cases rev
  · exact i.raise (le_max_left _ _)
  exact j.raise (le_max_right _ _)

end SquareFold.Units
